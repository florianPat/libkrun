use super::{
    defs::{self, uapi},
    proxy::{ProxyRemoval, RecvPkt},
};

use nix::errno::Errno;
use nix::fcntl::{fcntl, FcntlArg, OFlag};
use nix::sys::socket::{
    accept, bind, connect, listen, recv, send, shutdown, socket, AddressFamily, Backlog, MsgFlags,
    Shutdown, SockFlag, SockType, UnixAddr,
};
use std::collections::{HashMap, VecDeque};
use std::num::Wrapping;
use std::os::fd::{FromRawFd, OwnedFd};
use std::os::unix::io::{AsRawFd, RawFd};
use std::path::PathBuf;
use std::sync::{Arc, Mutex};

#[cfg(target_os = "macos")]
use super::super::linux_errno::linux_errno_raw;
use super::super::Queue as VirtQueue;
use super::muxer::{push_packet, MuxerRx};
use super::muxer_rxq::MuxerRxQ;
use super::packet::{TsiAcceptReq, TsiConnectReq, TsiListenReq, TsiSendtoAddr, VsockPacket};
use super::proxy::{NewProxyType, Proxy, ProxyError, ProxyStatus, ProxyUpdate};
use utils::epoll::EventSet;

use vm_memory::GuestMemoryMmap;

const SHUTDOWN_MASK: u32 = uapi::VSOCK_FLAGS_SHUTDOWN_RCV | uapi::VSOCK_FLAGS_SHUTDOWN_SEND;

pub struct UnixProxy {
    id: u64,
    cid: u64,
    fd: OwnedFd,
    pub status: ProxyStatus,
    mem: GuestMemoryMmap,
    queue: Arc<Mutex<VirtQueue>>,
    rxq: Arc<Mutex<MuxerRxQ>>,
    path: PathBuf,
    peer_port: u32,
    local_port: u32,
    control_port: u32,
    peer_shutdown: u32,
    host_read_closed: bool,
    /// Guest data waiting for room in the host socket.
    tx_queue: VecDeque<u8>,
    peer_fwd_cnt: Wrapping<u32>,
    peer_buf_alloc: u32,
    tx_cnt: Wrapping<u32>,
    last_tx_cnt_sent: Wrapping<u32>,
    push_cnt: Wrapping<u32>,
    rx_cnt: Wrapping<u32>,
}

fn proxy_fd_create(id: u64) -> Result<OwnedFd, ProxyError> {
    let fd = socket(
        AddressFamily::Unix,
        SockType::Stream,
        SockFlag::empty(),
        None,
    )
    .map_err(ProxyError::CreatingSocket)?;

    // macOS forces us to do this here instead of just using SockFlag::SOCK_NONBLOCK above.
    match fcntl(&fd, FcntlArg::F_GETFL) {
        Ok(flags) => match OFlag::from_bits(flags) {
            Some(flags) => {
                if let Err(e) = fcntl(&fd, FcntlArg::F_SETFL(flags | OFlag::O_NONBLOCK)) {
                    warn!("error switching to non-blocking: id={id}, err={e}");
                }
            }
            None => error!("invalid fd flags id={id}"),
        },
        Err(e) => error!("couldn't obtain fd flags id={id}, err={e}"),
    };

    #[cfg(target_os = "macos")]
    prepare_stream(&fd);

    Ok(fd)
}

#[cfg(target_os = "macos")]
fn prepare_stream(fd: &OwnedFd) {
    // macOS gives an AF_UNIX stream 8 KiB each way, and the sender's buffer bounds the flow.
    const BUFFER_SIZE: libc::c_int = 1024 * 1024;

    // nix doesn't provide an abstraction for SO_NOSIGPIPE, fall back to libc.
    for (name, value) in [
        (libc::SO_NOSIGPIPE, 1),
        (libc::SO_SNDBUF, BUFFER_SIZE),
        (libc::SO_RCVBUF, BUFFER_SIZE),
    ] {
        unsafe {
            libc::setsockopt(
                fd.as_raw_fd(),
                libc::SOL_SOCKET,
                name,
                &value as *const _ as *const libc::c_void,
                std::mem::size_of_val(&value) as libc::socklen_t,
            )
        };
    }
}

impl UnixProxy {
    #[allow(clippy::too_many_arguments)]
    pub fn new(
        id: u64,
        cid: u64,
        local_port: u32,
        control_port: u32,
        mem: GuestMemoryMmap,
        queue: Arc<Mutex<VirtQueue>>,
        rxq: Arc<Mutex<MuxerRxQ>>,
        path: PathBuf,
    ) -> Result<Self, ProxyError> {
        let fd = proxy_fd_create(id)?;

        Ok(UnixProxy {
            id,
            cid,
            local_port,
            peer_port: 0,
            control_port,
            peer_shutdown: 0,
            host_read_closed: false,
            tx_queue: VecDeque::new(),
            fd,
            status: ProxyStatus::Idle,
            mem,
            queue,
            rxq,
            peer_buf_alloc: 0,
            peer_fwd_cnt: Wrapping(0),
            path,
            tx_cnt: Wrapping(0),
            last_tx_cnt_sent: Wrapping(0),
            push_cnt: Wrapping(0),
            rx_cnt: Wrapping(0),
        })
    }

    #[allow(clippy::too_many_arguments)]
    pub fn new_reverse(
        id: u64,
        cid: u64,
        local_port: u32,
        peer_port: u32,
        fd: OwnedFd,
        mem: GuestMemoryMmap,
        queue: Arc<Mutex<VirtQueue>>,
        rxq: Arc<Mutex<MuxerRxQ>>,
    ) -> Self {
        debug!("new_reverse: id={id} local_port={local_port} peer_port={peer_port}");
        UnixProxy {
            id,
            cid,
            local_port,
            peer_port,
            control_port: 0,
            peer_shutdown: 0,
            host_read_closed: false,
            tx_queue: VecDeque::new(),
            fd,
            status: ProxyStatus::ReverseInit,
            mem,
            queue,
            rxq,
            rx_cnt: Wrapping(0),
            tx_cnt: Wrapping(0),
            last_tx_cnt_sent: Wrapping(0),
            peer_buf_alloc: 0,
            peer_fwd_cnt: Wrapping(0),
            push_cnt: Wrapping(0),
            path: Default::default(),
        }
    }

    fn switch_to_connected(&mut self) {
        self.status = ProxyStatus::Connected;
        // Accepted sockets start blocking, and a host peer that stops reading must not
        // block the thread that serves every other connection and device.
        match fcntl(&self.fd, FcntlArg::F_GETFL) {
            Ok(flags) => match OFlag::from_bits(flags) {
                Some(flags) => {
                    if let Err(e) = fcntl(&self.fd, FcntlArg::F_SETFL(flags | OFlag::O_NONBLOCK)) {
                        warn!("error switching to non-blocking: id={}, err={}", self.id, e);
                    }
                }
                None => error!("invalid fd flags id={}", self.id),
            },
            Err(e) => error!("couldn't obtain fd flags id={}, err={}", self.id, e),
        };
    }

    fn push_connect_rsp(&self, result: i32) {
        debug!(
            "push_connect_rsp: id: {}, control_port: {}, result: {}",
            self.id, self.control_port, result
        );

        // This response goes to the control port (DGRAM).
        let rx = MuxerRx::ConnResponse {
            local_port: 1025,
            peer_port: self.control_port,
            result,
        };
        push_packet(self.cid, rx, &self.rxq, &self.queue, &self.mem);
    }

    fn push_reset(&self) {
        debug!(
            "push_reset: id: {}, peer_port: {}, local_port: {}",
            self.id, self.peer_port, self.local_port
        );

        let rx = MuxerRx::Reset {
            local_port: self.local_port,
            peer_port: self.peer_port,
        };

        push_packet(self.cid, rx, &self.rxq, &self.queue, &self.mem);
    }

    fn event_interest(&self) -> EventSet {
        let mut events = EventSet::empty();
        if self.status == ProxyStatus::Connected
            && !self.host_read_closed
            && self.peer_shutdown != SHUTDOWN_MASK
        {
            events |= EventSet::IN;
        }
        if !self.tx_queue.is_empty() {
            events |= EventSet::OUT;
        }
        events
    }

    fn discard(&mut self) -> ProxyUpdate {
        // A connection that never reached Connected carries no data and is not
        // registered for polling yet, so there is nothing to reserve its id for.
        // Keeping it would leave the accepted host socket open, and its peer
        // blocked, until the reaper reclaims the proxy.
        let remove_proxy = match self.status {
            ProxyStatus::ReverseInit | ProxyStatus::Connecting => ProxyRemoval::Immediate,
            _ => ProxyRemoval::Deferred,
        };
        self.status = ProxyStatus::Closed;
        self.tx_queue = VecDeque::new();

        ProxyUpdate {
            remove_proxy,
            polling: Some((self.id, self.fd.as_raw_fd(), EventSet::empty())),
            ..Default::default()
        }
    }

    fn close(&mut self) -> ProxyUpdate {
        self.push_reset();
        ProxyUpdate {
            signal_queue: true,
            ..self.discard()
        }
    }

    /// Writes as much of `buf` as the host socket has room for.
    fn send_host(&self, buf: &[u8]) -> Result<usize, Errno> {
        #[cfg(target_os = "macos")]
        let flags = MsgFlags::empty();

        #[cfg(target_os = "linux")]
        let flags = MsgFlags::MSG_NOSIGNAL;

        let mut sent = 0;
        while sent < buf.len() {
            match send(self.fd.as_raw_fd(), &buf[sent..], flags) {
                Ok(cnt) => sent += cnt,
                Err(Errno::EINTR) => continue,
                Err(Errno::EAGAIN) => break,
                Err(e) => return Err(e),
            }
        }
        Ok(sent)
    }

    fn close_after_send_error(&mut self, err: Errno) -> ProxyUpdate {
        // Without a reset the guest's writes get lost and it blocks once its send
        // window is full.
        warn!("unix proxy send error: id={}, err={err}", self.id);
        self.close()
    }

    /// Returns credit to the guest once enough data was forwarded to the host.
    fn credit_update(&mut self, update: &mut ProxyUpdate) {
        if (self.tx_cnt - self.last_tx_cnt_sent).0 < self.peer_buf_alloc / 2 {
            return;
        }
        debug!(
            "sending credit update: id={}, tx_cnt={}, last_tx_cnt={}",
            self.id, self.tx_cnt, self.last_tx_cnt_sent
        );
        self.last_tx_cnt_sent = self.tx_cnt;

        let rx = MuxerRx::CreditUpdate {
            local_port: self.local_port,
            peer_port: self.peer_port,
            fwd_cnt: self.tx_cnt.0,
        };
        push_packet(self.cid, rx, &self.rxq, &self.queue, &self.mem);
        update.signal_queue = true;
    }

    fn flush_tx_queue(&mut self, update: &mut ProxyUpdate) {
        while !self.tx_queue.is_empty() {
            let chunk = self.tx_queue.as_slices().0;
            let len = chunk.len();
            match self.send_host(chunk) {
                Ok(sent) => {
                    self.tx_queue.drain(..sent);
                    self.tx_cnt += Wrapping(sent as u32);
                    if sent < len {
                        break;
                    }
                }
                Err(e) => {
                    *update = self.close_after_send_error(e);
                    return;
                }
            }
        }
        if self.tx_queue.is_empty() {
            self.tx_queue = VecDeque::new();
            if self.peer_shutdown & uapi::VSOCK_FLAGS_SHUTDOWN_SEND != 0 {
                self.shutdown_host(Shutdown::Write);
            }
            if self.peer_shutdown == SHUTDOWN_MASK {
                *update = self.close();
                return;
            }
        }
        self.credit_update(update);
        update.polling = Some((self.id, self.fd.as_raw_fd(), self.event_interest()));
    }

    fn shutdown_host(&self, how: Shutdown) {
        if let Err(e) = shutdown(self.fd.as_raw_fd(), how) {
            debug!("error sending shutdown({how:?}) to socket: {e}");
        }
    }

    fn peer_avail_credit(&self) -> usize {
        (Wrapping(self.peer_buf_alloc) - (self.rx_cnt - self.peer_fwd_cnt)).0 as usize
    }

    fn recv_to_pkt(&self, pkt: &mut VsockPacket) -> Result<RecvPkt, Errno> {
        if let Some(buf) = pkt.buf_mut() {
            let peer_credit = self.peer_avail_credit();
            let max_len = std::cmp::min(buf.len(), peer_credit);

            debug!(
                "recv_to_pkt: peer_avail_credit={}, buf.len={}, max_len={}",
                self.peer_avail_credit(),
                buf.len(),
                max_len
            );

            if max_len == 0 {
                return Ok(RecvPkt::WaitForCredit);
            }

            match recv(
                self.fd.as_raw_fd(),
                &mut buf[..max_len],
                MsgFlags::MSG_DONTWAIT,
            ) {
                Ok(cnt) => {
                    debug!("recv cnt={cnt}");
                    if cnt > 0 {
                        debug!("recv rx_cnt={}", self.rx_cnt);
                        Ok(RecvPkt::Read(cnt))
                    } else {
                        Ok(RecvPkt::Close)
                    }
                }
                Err(Errno::EAGAIN | Errno::EINTR) => Ok(RecvPkt::Error),
                Err(e) => Err(e),
            }
        } else {
            debug!("recv_pkt: pkt without buf");
            Ok(RecvPkt::Error)
        }
    }

    fn recv_pkt(&mut self) -> (bool, bool) {
        let mut have_used = false;
        let mut wait_credit = false;
        let mut queue = self.queue.lock().unwrap();

        while !self.host_read_closed {
            let Some(head) = queue.pop(&self.mem) else {
                break;
            };
            let len = match VsockPacket::from_rx_virtq_head(&head) {
                Ok(mut pkt) => match self.recv_to_pkt(&mut pkt) {
                    Ok(RecvPkt::WaitForCredit) => {
                        wait_credit = true;
                        0
                    }
                    Ok(RecvPkt::Read(cnt)) => {
                        self.rx_cnt += Wrapping(cnt as u32);
                        self.init_data_pkt(&mut pkt);
                        pkt.set_len(cnt as u32);
                        pkt.hdr().len() + cnt
                    }
                    // The host side stopped writing, but it may still read the guest's
                    // reply, so this must not be a reset.
                    Ok(RecvPkt::Close) => {
                        self.host_read_closed = true;
                        self.init_data_pkt(&mut pkt);
                        pkt.set_op(uapi::VSOCK_OP_SHUTDOWN)
                            .set_flags(uapi::VSOCK_FLAGS_SHUTDOWN_SEND)
                            .set_len(0);
                        pkt.hdr().len()
                    }
                    Ok(RecvPkt::Error) => 0,
                    Err(e) => {
                        debug!("recv_pkt: socket error: {e}");
                        self.status = ProxyStatus::Closed;
                        0
                    }
                },
                Err(e) => {
                    debug!("recv_pkt: RX queue error: {e:?}");
                    0
                }
            };

            if len == 0 {
                queue.undo_pop();
                break;
            } else {
                have_used = true;
                self.push_cnt += Wrapping(len as u32);
                debug!(
                    "recv_pkt: pushing packet with {} bytes, push_cnt={}",
                    len, self.push_cnt
                );
                if let Err(e) = queue.add_used(&self.mem, head.index, len as u32) {
                    error!("failed to add used elements to the queue: {e:?}");
                }
            }
        }

        debug!("recv_pkt: have_used={have_used}");
        (have_used, wait_credit)
    }

    fn init_data_pkt(&self, pkt: &mut VsockPacket) {
        debug!(
            "init_data_pkt: id={}, local_port={}, peer_port={}",
            self.id, self.local_port, self.peer_port
        );

        pkt.set_op(uapi::VSOCK_OP_RW)
            .set_src_cid(uapi::VSOCK_HOST_CID)
            .set_dst_cid(self.cid)
            .set_src_port(self.local_port)
            .set_dst_port(self.peer_port)
            .set_type(uapi::VSOCK_TYPE_STREAM)
            .set_buf_alloc(defs::CONN_TX_BUF_SIZE as u32)
            .set_fwd_cnt(self.tx_cnt.0);
    }

    fn do_shutdown(&self, pkt: &VsockPacket) {
        let recv_off = pkt.flags() & uapi::VSOCK_FLAGS_SHUTDOWN_RCV != 0;
        let send_off = pkt.flags() & uapi::VSOCK_FLAGS_SHUTDOWN_SEND != 0;

        // One direction at a time: on macOS, SHUT_RDWR fails with ENOTCONN once the
        // peer has shut down its write side, and the host never sees EOF.
        // Data still waiting for the host goes out before the write side closes.
        if send_off && self.tx_queue.is_empty() {
            self.shutdown_host(Shutdown::Write);
        }
        if recv_off {
            self.shutdown_host(Shutdown::Read);
        }
    }
}

impl Proxy for UnixProxy {
    fn id(&self) -> u64 {
        self.id
    }

    fn status(&self) -> ProxyStatus {
        self.status
    }

    fn connect(&mut self, _pkt: &VsockPacket, _req: TsiConnectReq) -> ProxyUpdate {
        let mut update = ProxyUpdate::default();

        let addr = UnixAddr::new(&self.path).unwrap();

        let result = match connect(self.fd.as_raw_fd(), &addr) {
            Ok(()) => {
                debug!("connect: Connected");
                self.switch_to_connected();
                0
            }
            Err(nix::errno::Errno::EINPROGRESS) => {
                debug!("connect: Connecting");
                self.status = ProxyStatus::Connecting;
                0
            }
            Err(e) => {
                debug!("Error connecting: {e}");
                #[cfg(target_os = "macos")]
                let errno = -linux_errno_raw(Errno::last_raw());
                #[cfg(target_os = "linux")]
                let errno = -Errno::last_raw();
                errno
            }
        };

        if self.status == ProxyStatus::Connecting {
            update.polling = Some((self.id, self.fd.as_raw_fd(), EventSet::IN | EventSet::OUT));
        } else {
            if self.status == ProxyStatus::Connected {
                update.polling = Some((self.id, self.fd.as_raw_fd(), EventSet::IN));
            }
            self.push_connect_rsp(result);
        }

        update
    }

    fn confirm_connect(&mut self, pkt: &VsockPacket) -> Option<ProxyUpdate> {
        if self.status == ProxyStatus::Closed || self.peer_shutdown == SHUTDOWN_MASK {
            self.push_reset();
            return None;
        }

        debug!(
            "confirm_connect: local_port={} peer_port={}, src_port={}, dst_port={}",
            pkt.dst_port(),
            pkt.src_port(),
            self.local_port,
            self.peer_port,
        );

        self.peer_buf_alloc = pkt.buf_alloc();
        self.peer_fwd_cnt = Wrapping(pkt.fwd_cnt());

        self.local_port = pkt.dst_port();
        self.peer_port = pkt.src_port();

        // This response goes to the connection.
        let rx = MuxerRx::OpResponse {
            local_port: pkt.dst_port(),
            peer_port: pkt.src_port(),
        };
        push_packet(self.cid, rx, &self.rxq, &self.queue, &self.mem);

        None
    }

    fn getpeername(&mut self, _pkt: &VsockPacket) {
        todo!();
    }

    fn sendmsg(&mut self, pkt: &VsockPacket) -> ProxyUpdate {
        let mut update = ProxyUpdate::default();
        if self.status == ProxyStatus::Closed || self.peer_shutdown == SHUTDOWN_MASK {
            return update;
        }
        let Some(data) = pkt.buf() else {
            debug!("sendmsg: pkt without buf");
            return update;
        };

        let was_empty = self.tx_queue.is_empty();
        let sent = if was_empty {
            match self.send_host(data) {
                Ok(sent) => sent,
                Err(e) => return self.close_after_send_error(e),
            }
        } else {
            0
        };
        self.tx_cnt += Wrapping(sent as u32);

        let rest = &data[sent..];
        if self.tx_queue.len() + rest.len() > defs::CONN_TX_BUF_SIZE {
            warn!("guest exceeded its send credit: id={}", self.id);
            return self.close();
        }
        self.tx_queue.extend(rest);
        if was_empty && !rest.is_empty() {
            update.polling = Some((self.id, self.fd.as_raw_fd(), self.event_interest()));
        }
        self.credit_update(&mut update);

        update
    }

    fn sendto_addr(&mut self, _req: TsiSendtoAddr) -> ProxyUpdate {
        todo!();
    }

    fn listen(
        &mut self,
        _pkt: &VsockPacket,
        _req: TsiListenReq,
        _host_port_map: &Option<HashMap<u16, u16>>,
    ) -> ProxyUpdate {
        todo!();
    }

    fn accept(&mut self, _req: TsiAcceptReq) -> ProxyUpdate {
        todo!();
    }

    fn update_peer_credit(&mut self, pkt: &VsockPacket) -> ProxyUpdate {
        debug!(
            "update_credit: buf_alloc={} rx_cnt={} fwd_cnt={}",
            pkt.buf_alloc(),
            self.rx_cnt,
            pkt.fwd_cnt()
        );
        self.peer_buf_alloc = pkt.buf_alloc();
        self.peer_fwd_cnt = Wrapping(pkt.fwd_cnt());

        if self.host_read_closed
            || self.status != ProxyStatus::WaitingCreditUpdate
            || self.peer_avail_credit() == 0
        {
            return ProxyUpdate::default();
        }

        self.status = ProxyStatus::Connected;

        ProxyUpdate {
            polling: Some((self.id, self.fd.as_raw_fd(), self.event_interest())),
            ..Default::default()
        }
    }

    fn push_op_request(&self) {
        debug!(
            "push_op_request: id={}, local_port={} peer_port={}",
            self.id, self.local_port, self.peer_port
        );

        // This packet goes to the connection.
        let rx = MuxerRx::OpRequest {
            local_port: self.local_port,
            peer_port: self.peer_port,
        };
        push_packet(self.cid, rx, &self.rxq, &self.queue, &self.mem);
    }

    fn process_op_response(&mut self, pkt: &VsockPacket) -> ProxyUpdate {
        debug!(
            "process_op_response: id={} src_port={} dst_port={}",
            self.id,
            pkt.src_port(),
            pkt.dst_port()
        );

        self.peer_buf_alloc = pkt.buf_alloc();
        self.peer_fwd_cnt = Wrapping(pkt.fwd_cnt());

        self.switch_to_connected();

        ProxyUpdate {
            polling: Some((self.id, self.fd.as_raw_fd(), EventSet::IN)),
            ..Default::default()
        }
    }

    fn enqueue_accept(&mut self) {
        todo!();
    }

    fn shutdown(&mut self, pkt: &VsockPacket) -> ProxyUpdate {
        let shutdown = pkt.flags() & SHUTDOWN_MASK;
        if shutdown == 0
            || self.peer_shutdown == SHUTDOWN_MASK
            || self.status == ProxyStatus::Closed
        {
            return ProxyUpdate::default();
        }

        self.peer_shutdown |= shutdown;
        self.do_shutdown(pkt);

        if self.peer_shutdown != SHUTDOWN_MASK {
            return ProxyUpdate::default();
        }

        if !self.tx_queue.is_empty() {
            return ProxyUpdate {
                polling: Some((self.id, self.fd.as_raw_fd(), self.event_interest())),
                ..Default::default()
            };
        }

        self.close()
    }

    fn release(&mut self) -> ProxyUpdate {
        debug!(
            "release: id={}, tx_cnt={}, last_tx_cnt={}",
            self.id, self.tx_cnt, self.last_tx_cnt_sent
        );

        // Linux resets a closed socket when its shutdown isn't answered within 8 s. The
        // data it sent before that is still owed to a slow host peer.
        if self.peer_shutdown == SHUTDOWN_MASK && !self.tx_queue.is_empty() {
            return ProxyUpdate::default();
        }

        self.discard()
    }

    fn process_event(&mut self, evset: EventSet) -> ProxyUpdate {
        let mut update = ProxyUpdate::default();

        // A hung-up stream can still contain data, including more than the guest
        // currently has buffers or credit for. Only recv() can establish EOF.
        if evset.contains(EventSet::HANG_UP)
            && (self.peer_shutdown == SHUTDOWN_MASK
                || !matches!(
                    self.status,
                    ProxyStatus::Connected | ProxyStatus::WaitingCreditUpdate
                ))
        {
            debug!("process_event: HANG_UP");

            if self.status == ProxyStatus::Connecting {
                self.push_connect_rsp(-libc::ECONNREFUSED);
            } else {
                self.push_reset();
            }

            self.status = ProxyStatus::Closed;
            update.polling = Some((self.id, self.fd.as_raw_fd(), EventSet::empty()));
            update.signal_queue = true;
            update.remove_proxy = ProxyRemoval::Deferred;

            return update;
        }

        if evset.intersects(EventSet::IN | EventSet::HANG_UP) {
            debug!("process_event: IN");
            if self.event_interest().contains(EventSet::IN) {
                let (signal_queue, wait_credit) = self.recv_pkt();
                update.signal_queue = signal_queue;

                if wait_credit && self.status != ProxyStatus::WaitingCreditUpdate {
                    self.status = ProxyStatus::WaitingCreditUpdate;
                    let rx = MuxerRx::CreditRequest {
                        local_port: self.local_port,
                        peer_port: self.peer_port,
                        fwd_cnt: self.tx_cnt.0,
                    };
                    update.push_credit_req = Some(rx);
                }

                if self.status == ProxyStatus::Closed {
                    debug!(
                        "process_event: endpoint closed, sending reset: id={}",
                        self.id
                    );

                    return self.close();
                } else if self.host_read_closed || self.status == ProxyStatus::WaitingCreditUpdate {
                    debug!("process_event: disabling read polling");
                    update.polling = Some((self.id, self.fd.as_raw_fd(), self.event_interest()));
                }
            } else {
                debug!("EventSet::IN while not connected: {:?}", self.status);
            }
        }

        if evset.contains(EventSet::OUT) {
            debug!("process_event: OUT");
            if self.status == ProxyStatus::Connecting {
                self.switch_to_connected();
                self.push_connect_rsp(0);
                update.signal_queue = true;
                update.polling = Some((self.id(), self.fd.as_raw_fd(), EventSet::IN));
            } else if !self.tx_queue.is_empty() {
                self.flush_tx_queue(&mut update);
            } else {
                debug!("EventSet::OUT with nothing to send: {:?}", self.status);
            }
        }

        update
    }
}

impl AsRawFd for UnixProxy {
    fn as_raw_fd(&self) -> RawFd {
        self.fd.as_raw_fd()
    }
}

pub struct UnixAcceptorProxy {
    id: u64,
    fd: OwnedFd,
    peer_port: u32,
}

impl UnixAcceptorProxy {
    pub fn new(id: u64, path: &PathBuf, peer_port: u32) -> Result<Self, ProxyError> {
        let fd = socket(
            AddressFamily::Unix,
            SockType::Stream,
            SockFlag::empty(),
            None,
        )
        .map_err(ProxyError::CreatingSocket)?;
        bind(
            fd.as_raw_fd(),
            &UnixAddr::new(path).map_err(ProxyError::CreatingSocket)?,
        )
        .map_err(ProxyError::CreatingSocket)?;
        listen(&fd, Backlog::new(5).map_err(ProxyError::CreatingSocket)?)
            .map_err(ProxyError::CreatingSocket)?;
        Ok(UnixAcceptorProxy { id, fd, peer_port })
    }
}

impl Proxy for UnixAcceptorProxy {
    fn id(&self) -> u64 {
        self.id
    }
    fn status(&self) -> ProxyStatus {
        ProxyStatus::WaitingOnAccept
    }
    fn connect(&mut self, _: &VsockPacket, _: TsiConnectReq) -> ProxyUpdate {
        unreachable!()
    }
    fn getpeername(&mut self, _: &VsockPacket) {
        unreachable!()
    }
    fn sendmsg(&mut self, _: &VsockPacket) -> ProxyUpdate {
        unreachable!()
    }
    fn sendto_addr(&mut self, _: TsiSendtoAddr) -> ProxyUpdate {
        unreachable!()
    }
    fn listen(
        &mut self,
        _: &VsockPacket,
        _: TsiListenReq,
        _: &Option<HashMap<u16, u16>>,
    ) -> ProxyUpdate {
        unreachable!()
    }
    fn accept(&mut self, _: TsiAcceptReq) -> ProxyUpdate {
        unreachable!()
    }
    fn update_peer_credit(&mut self, _: &VsockPacket) -> ProxyUpdate {
        unreachable!()
    }
    fn process_op_response(&mut self, _: &VsockPacket) -> ProxyUpdate {
        unreachable!()
    }
    fn release(&mut self) -> ProxyUpdate {
        unreachable!()
    }
    fn process_event(&mut self, evset: EventSet) -> ProxyUpdate {
        let mut update = ProxyUpdate::default();

        if evset.contains(EventSet::HANG_UP) {
            debug!("process_event: HANG_UP");
            update.polling = Some((self.id, self.fd.as_raw_fd(), EventSet::empty()));
            update.signal_queue = true;
            update.remove_proxy = ProxyRemoval::Deferred;
            return update;
        }
        if evset.contains(EventSet::IN) {
            match accept(self.fd.as_raw_fd()) {
                Ok(accept_fd) => {
                    // Safe because we've just obtained the FD from the `accept` call above.
                    let new_fd = unsafe { OwnedFd::from_raw_fd(accept_fd) };
                    #[cfg(target_os = "macos")]
                    prepare_stream(&new_fd);
                    update.new_proxy = Some((
                        self.peer_port,
                        new_fd,
                        AddressFamily::Unix,
                        NewProxyType::Unix,
                    ));
                }
                Err(e) => warn!("error accepting connection: id={}, err={}", self.id, e),
            };
            update.signal_queue = true;
        }
        update
    }
}

impl AsRawFd for UnixAcceptorProxy {
    fn as_raw_fd(&self) -> RawFd {
        self.fd.as_raw_fd()
    }
}

#[cfg(test)]
mod tests {
    use std::io::{Read, Write};
    use std::net::Shutdown as HostShutdown;
    use std::os::unix::net::UnixStream;
    use std::time::Duration;

    use vm_memory::{Bytes, GuestAddress};

    use super::*;
    use crate::virtio::queue::tests::VirtQueue as GuestQueue;
    use crate::virtio::queue::{VIRTQ_DESC_F_NEXT, VIRTQ_DESC_F_WRITE};
    use crate::virtio::vsock::packet::VSOCK_PKT_HDR_SIZE;

    const RX_BUFFERS: u16 = 8;
    const RX_BUFFER_LEN: u32 = 64;
    const RX_BUFFER_BASE: u64 = 0x4000;

    fn memory() -> GuestMemoryMmap {
        GuestMemoryMmap::from_ranges(&[(GuestAddress(0), 0x10000)]).unwrap()
    }

    /// A connected proxy whose guest has posted `RX_BUFFERS` buffers, and the host's socket.
    fn connected<'a>(
        mem: &'a GuestMemoryMmap,
    ) -> (UnixProxy, UnixStream, GuestQueue<'a>, Arc<Mutex<MuxerRxQ>>) {
        let (socket, peer) = UnixStream::pair().unwrap();
        peer.set_read_timeout(Some(Duration::from_secs(5))).unwrap();
        let socket = OwnedFd::from(socket);
        #[cfg(target_os = "macos")]
        prepare_stream(&socket);
        let ring = GuestQueue::new(GuestAddress(0), mem, 2 * RX_BUFFERS);
        for i in 0..RX_BUFFERS {
            let addr = RX_BUFFER_BASE + u64::from(i) * 0x100;
            let desc = usize::from(2 * i);
            ring.dtable[desc].set(
                addr,
                VSOCK_PKT_HDR_SIZE as u32,
                VIRTQ_DESC_F_WRITE | VIRTQ_DESC_F_NEXT,
                2 * i + 1,
            );
            ring.dtable[desc + 1].set(addr + 0x80, RX_BUFFER_LEN, VIRTQ_DESC_F_WRITE, 0);
            ring.avail.ring[usize::from(i)].set(2 * i);
        }
        ring.avail.idx.set(RX_BUFFERS);

        let rxq = Arc::new(Mutex::new(MuxerRxQ::new()));
        let mut proxy = UnixProxy::new_reverse(
            1,
            3,
            620,
            1024,
            socket,
            mem.clone(),
            Arc::new(Mutex::new(ring.create_queue())),
            rxq.clone(),
        );
        proxy.peer_buf_alloc = 256 * 1024;
        proxy.switch_to_connected();
        (proxy, peer, ring, rxq)
    }

    /// Operation and flags of the n-th packet the guest received.
    fn received(mem: &GuestMemoryMmap, n: u64) -> (u16, u32) {
        let hdr = RX_BUFFER_BASE + n * 0x100;
        (
            u16::from_le(mem.read_obj(GuestAddress(hdr + 30)).unwrap()),
            u32::from_le(mem.read_obj(GuestAddress(hdr + 32)).unwrap()),
        )
    }

    /// Calls `f` with a packet the guest sent.
    fn with_packet<R>(
        mem: &GuestMemoryMmap,
        flags: u32,
        data: &[u8],
        f: impl FnOnce(&VsockPacket) -> R,
    ) -> R {
        let (hdr, buf) = (GuestAddress(0x8000), GuestAddress(0x9000));
        mem.write_slice(&[0; VSOCK_PKT_HDR_SIZE], hdr).unwrap();
        mem.write_slice(data, buf).unwrap();
        let ring = GuestQueue::new(GuestAddress(0x2000), mem, 2);
        ring.dtable[0].set(hdr.0, VSOCK_PKT_HDR_SIZE as u32, VIRTQ_DESC_F_NEXT, 1);
        ring.dtable[1].set(buf.0, data.len() as u32, 0, 0);
        ring.avail.ring[0].set(0);
        ring.avail.idx.set(1);
        mem.write_obj((data.len() as u32).to_le(), GuestAddress(hdr.0 + 24))
            .unwrap();
        let mut queue = ring.create_queue();
        let head = queue.pop(mem).unwrap();
        let mut pkt = VsockPacket::from_tx_virtq_head(&head).unwrap();
        pkt.set_flags(flags).set_buf_alloc(256 * 1024);
        f(&pkt)
    }

    #[test]
    fn host_half_close_leaves_the_guest_able_to_reply() {
        let mem = memory();
        let (mut proxy, mut peer, _ring, _rxq) = connected(&mem);
        peer.write_all(b"request").unwrap();
        peer.shutdown(HostShutdown::Write).unwrap();

        let update = proxy.process_event(EventSet::IN | EventSet::READ_HANG_UP);
        assert_eq!(received(&mem, 0).0, uapi::VSOCK_OP_RW);
        assert_eq!(
            received(&mem, 1),
            (uapi::VSOCK_OP_SHUTDOWN, uapi::VSOCK_FLAGS_SHUTDOWN_SEND)
        );
        assert!(matches!(update.remove_proxy, ProxyRemoval::Keep));
        assert_eq!(update.polling.unwrap().2, EventSet::empty());

        let update = with_packet(&mem, 0, &[], |pkt| proxy.update_peer_credit(pkt));
        assert!(update.polling.is_none());

        with_packet(&mem, 0, b"reply", |pkt| proxy.sendmsg(pkt));
        let update = with_packet(&mem, SHUTDOWN_MASK, &[], |pkt| proxy.shutdown(pkt));
        assert_eq!(update.polling.unwrap().2, EventSet::empty());
        let mut reply = Vec::new();
        peer.read_to_end(&mut reply).unwrap();
        assert_eq!(reply, b"reply");
    }

    #[test]
    fn writing_to_a_closed_host_peer_resets_the_stream() {
        let mem = memory();
        let (mut proxy, peer, ring, _rxq) = connected(&mem);
        drop(peer);

        let update = with_packet(&mem, 0, b"lost", |pkt| proxy.sendmsg(pkt));
        assert_eq!(received(&mem, 0).0, uapi::VSOCK_OP_RST);
        assert_eq!(proxy.status(), ProxyStatus::Closed);
        assert_eq!(update.polling.unwrap().2, EventSet::empty());

        with_packet(&mem, 0, b"lost", |pkt| proxy.sendmsg(pkt));
        assert_eq!(ring.used.idx.get(), 1);
    }

    #[cfg(target_os = "macos")]
    #[test]
    fn created_sockets_get_large_buffers() {
        use nix::sys::socket::{getsockopt, sockopt};

        let fd = proxy_fd_create(1).unwrap();
        assert_eq!(getsockopt(&fd, sockopt::SndBuf).unwrap(), 1024 * 1024);
        assert_eq!(getsockopt(&fd, sockopt::RcvBuf).unwrap(), 1024 * 1024);
    }

    fn pattern(len: usize) -> Vec<u8> {
        (0..len).map(|i| (i % 251) as u8).collect()
    }

    /// Streams `data` from the guest and returns the events the proxy wants to be polled for.
    fn stream(mem: &GuestMemoryMmap, proxy: &mut UnixProxy, data: &[u8]) -> EventSet {
        let mut polled = EventSet::IN;
        for chunk in data.chunks(4096) {
            let update = with_packet(mem, 0, chunk, |pkt| proxy.sendmsg(pkt));
            if let Some((_, _, events)) = update.polling {
                polled = events;
            }
        }
        polled
    }

    /// Reads on the host until the proxy has nothing left to write.
    fn drain(proxy: &mut UnixProxy, peer: &mut UnixStream, len: usize) -> (Vec<u8>, ProxyUpdate) {
        let mut data = vec![0; len];
        let mut read = 0;
        loop {
            read += peer.read(&mut data[read..]).unwrap();
            let update = proxy.process_event(EventSet::OUT);
            if proxy.tx_queue.is_empty() {
                peer.read_exact(&mut data[read..]).unwrap();
                return (data, update);
            }
        }
    }

    #[test]
    fn a_host_peer_that_stops_reading_does_not_block() {
        let mem = memory();
        let (mut proxy, mut peer, _ring, _rxq) = connected(&mem);
        let data = pattern(4 * 1024 * 1024);

        let polled = stream(&mem, &mut proxy, &data);
        assert_eq!(polled, EventSet::IN | EventSet::OUT);
        assert!(!proxy.tx_queue.is_empty());
        assert_eq!(proxy.tx_cnt.0 as usize + proxy.tx_queue.len(), data.len());

        let (received, update) = drain(&mut proxy, &mut peer, data.len());
        assert!(received == data);
        assert_eq!(update.polling.unwrap().2, EventSet::IN);
        assert_eq!(proxy.tx_cnt.0 as usize, data.len());
    }

    #[test]
    fn queued_data_reaches_the_host_after_the_guest_closed() {
        let mem = memory();
        let (mut proxy, mut peer, _ring, _rxq) = connected(&mem);
        let data = pattern(4 * 1024 * 1024);
        stream(&mem, &mut proxy, &data);

        let update = with_packet(&mem, SHUTDOWN_MASK, &[], |pkt| proxy.shutdown(pkt));
        assert_eq!(update.polling.unwrap().2, EventSet::OUT);
        assert!(matches!(update.remove_proxy, ProxyRemoval::Keep));
        // The guest gives up waiting for the answer to its shutdown.
        assert!(matches!(proxy.release().remove_proxy, ProxyRemoval::Keep));

        let (received, update) = drain(&mut proxy, &mut peer, data.len());
        assert!(received == data);
        assert_eq!(peer.read(&mut [0]).unwrap(), 0);
        assert_eq!(proxy.status(), ProxyStatus::Closed);
        assert_eq!(update.polling.unwrap().2, EventSet::empty());
        assert!(matches!(update.remove_proxy, ProxyRemoval::Deferred));
    }

    #[test]
    fn a_guest_that_ignores_its_send_credit_is_reset() {
        let mem = memory();
        let (mut proxy, _peer, _ring, _rxq) = connected(&mem);
        proxy.peer_buf_alloc = u32::MAX;

        stream(
            &mem,
            &mut proxy,
            &vec![0; defs::CONN_TX_BUF_SIZE + 4 * 1024 * 1024],
        );
        assert_eq!(proxy.status(), ProxyStatus::Closed);
        assert!(proxy.tx_queue.is_empty());
        assert_eq!(received(&mem, 0).0, uapi::VSOCK_OP_RST);
    }
}
