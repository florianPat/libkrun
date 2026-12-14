#[cfg(target_os = "macos")]
use crossbeam_channel::Sender;
#[cfg(target_os = "macos")]
use utils::worker_message::WorkerMessage;

use std::io;
use std::os::fd::AsRawFd;
use std::sync::atomic::{AtomicI32, AtomicU64, Ordering};
use std::sync::{Arc, Mutex, OnceLock, RwLock};
use std::thread;
use std::time::{Duration, Instant};

use utils::epoll::{ControlOperation, Epoll, EpollEvent, EventSet};
use utils::eventfd::EventFd;
use vm_memory::{Bytes, GuestMemoryMmap};

use super::super::{DescriptorChain, FsError, Queue};
use super::augment_fs::AugmentFs;
use super::descriptor_utils::{Reader, Writer};
use super::fuse::{InHeader, Opcode, WriteIn};
use super::inode_alloc::InodeAllocator;
use super::null_fs::NullFs;
use super::passthrough::{self, PassthroughFs};
use super::read_only::PassthroughFsRo;
use super::server::Server;
use super::virtual_entry::VirtualDirEntry;
use crate::virtio::{InterruptTransport, VirtioShmRegion};

pub enum FsServer {
    ReadWrite(Server<AugmentFs<PassthroughFs>>),
    ReadOnly(Server<AugmentFs<PassthroughFsRo>>),
    Null(Server<AugmentFs<NullFs>>),
}

impl FsServer {
    #[cfg(target_os = "macos")]
    pub fn passthrough(&self) -> Option<&PassthroughFs> {
        match self {
            FsServer::ReadWrite(s) => Some(s.fs().inner()),
            _ => None,
        }
    }

    // Inline serving is only wired up on macOS.
    fn writeback(&self) -> bool {
        #[cfg(target_os = "macos")]
        return self.passthrough().is_some_and(|fs| fs.writeback());
        #[cfg(not(target_os = "macos"))]
        false
    }

    fn handle_message(
        &self,
        r: Reader,
        w: Writer,
        allow_idmap: bool,
        shm_region: &Option<VirtioShmRegion>,
        exit_code: &Arc<AtomicI32>,
        #[cfg(target_os = "macos")] map_sender: &Option<Sender<WorkerMessage>>,
    ) -> super::Result<usize> {
        match self {
            FsServer::ReadWrite(s) => s.handle_message(
                r,
                w,
                allow_idmap,
                shm_region,
                exit_code,
                #[cfg(target_os = "macos")]
                map_sender,
            ),
            FsServer::ReadOnly(s) => s.handle_message(
                r,
                w,
                allow_idmap,
                shm_region,
                exit_code,
                #[cfg(target_os = "macos")]
                map_sender,
            ),
            FsServer::Null(s) => s.handle_message(
                r,
                w,
                allow_idmap,
                shm_region,
                exit_code,
                #[cfg(target_os = "macos")]
                map_sender,
            ),
        }
    }
}

// Waking the worker through the queue eventfd takes several microseconds on macOS, about as long
// as serving a GETATTR; a guest thread usually sends its next request well within this window.
const POLL_TIME: Duration = Duration::from_micros(50);

/// A request queue with its notification eventfd. The worker thread serves it, and in inline mode
/// also the vCPU thread that notified it, whichever holds the lock.
pub struct SharedQueue {
    queue: Mutex<Queue>,
    evt: Arc<EventFd>,
    // When a thread last finished serving this queue, in ns since START; 0 for never.
    last_served: AtomicU64,
}

impl SharedQueue {
    pub fn new(queue: Queue, evt: Arc<EventFd>) -> Self {
        Self {
            queue: Mutex::new(queue),
            evt,
            last_served: AtomicU64::new(0),
        }
    }

    fn mark_served(&self) {
        self.last_served.store(now_ns().max(1), Ordering::Relaxed);
    }
}

static START: OnceLock<Instant> = OnceLock::new();

fn now_ns() -> u64 {
    START.get_or_init(Instant::now).elapsed().as_nanos() as u64
}

/// What serving a request needs; shared by the workers and vCPU threads of a device.
pub struct FsContext {
    pub interrupt: InterruptTransport,
    pub mem: GuestMemoryMmap,
    pub allow_idmap: bool,
    pub shm_region: Option<VirtioShmRegion>,
    pub server: Arc<FsServer>,
    pub exit_code: Arc<AtomicI32>,
    #[cfg(target_os = "macos")]
    pub map_sender: Option<Sender<WorkerMessage>>,
}

impl FsContext {
    /// Serves up to `limit` requests from `queue` and returns how many it served. With `inline`, it
    /// stops before a request that should not hold up a vCPU and also returns true.
    fn process_queue(&self, queue: &mut Queue, limit: usize, inline: bool) -> (usize, bool) {
        let mut served = 0;
        while served < limit {
            let Some(head) = queue.pop(&self.mem) else {
                break;
            };
            if inline && !serve_inline(&self.mem, &head, self.server.writeback()) {
                queue.undo_pop();
                return (served, true);
            }
            served += 1;
            let reader = Reader::new(&self.mem, head.clone()).map_err(FsError::QueueReader);
            let writer = Writer::new(&self.mem, head.clone()).map_err(FsError::QueueWriter);
            let result = match (reader, writer) {
                (Ok(reader), Ok(writer)) => self.server.handle_message(
                    reader,
                    writer,
                    self.allow_idmap,
                    &self.shm_region,
                    &self.exit_code,
                    #[cfg(target_os = "macos")]
                    &self.map_sender,
                ),
                (Err(e), _) | (_, Err(e)) => Err(e),
            };
            let len = result.unwrap_or_else(|e| {
                error!("error handling message: {e:?}");
                0
            });

            if let Err(e) = queue.add_used(&self.mem, head.index, len as u32) {
                error!("failed to add used elements to the queue: {e:?}");
            }

            if queue.needs_notification(&self.mem).unwrap() {
                self.interrupt.signal_used_queue();
            }
        }
        (served, false)
    }
}

/// Whether a vCPU should serve this request itself. The guest sends asynchronous requests (RELEASE,
/// readahead READ, writeback WRITE) while holding a spinlock that its other vCPUs then spin on, and
/// data, sync and lock requests take long; those go to the worker, as do requests the guest does
/// not poll for.
fn serve_inline(mem: &GuestMemoryMmap, head: &DescriptorChain, writeback: bool) -> bool {
    if (head.len as usize) < std::mem::size_of::<InHeader>() {
        return true;
    }
    let Ok(h) = mem.read_obj::<InHeader>(head.addr) else {
        return true;
    };
    if h.opcode == Opcode::Write as u32 {
        return !writeback && h.len as usize <= INLINE_WRITE_MAX;
    }
    ![
        Opcode::Read,
        Opcode::Release,
        Opcode::Releasedir,
        Opcode::Fsync,
        Opcode::Fsyncdir,
        Opcode::Setlkw,
        Opcode::Fallocate,
        Opcode::CopyFileRange,
        Opcode::SetupMapping,
        Opcode::RemoveMapping,
        Opcode::Forget,
        Opcode::BatchForget,
        Opcode::Interrupt,
    ]
    .iter()
    .any(|&op| op as u32 == h.opcode)
}

// The guest module polls for WRITE replies up to 64 KiB of data (poll_write_max).
const INLINE_WRITE_MAX: usize =
    std::mem::size_of::<InHeader>() + std::mem::size_of::<WriteIn>() + 64 * 1024;

/// Serves request queues on the vCPU thread that notified them, as long as no other thread is
/// serving the same queue, at most `KRUN_FS_INLINE_MAX` requests per notification.
///
/// By default (`KRUN_FS_INLINE=1`) it does so only for a queue that has been idle for at least
/// `KRUN_FS_INLINE_IDLE_US` (default 10): a request that follows the previous one more closely goes
/// to the worker, which then polls for the rest of the burst. Serving on the vCPU adds the request's
/// service time to the guest's MMIO exit, which a polling worker overlaps with it; it saves the
/// wakeup of a sleeping worker.
/// `KRUN_FS_INLINE=2` serves every notification inline, `KRUN_FS_INLINE=0` none.
pub struct InlineQueues {
    max: usize,
    min_idle_ns: u64,
    // Indexed by queue index; None for queues that only the worker serves.
    active: RwLock<Option<(Arc<FsContext>, Vec<Option<Arc<SharedQueue>>>)>>,
}

impl InlineQueues {
    pub fn from_env() -> Self {
        let max = std::env::var("KRUN_FS_INLINE_MAX")
            .ok()
            .and_then(|v| v.parse().ok())
            .unwrap_or(DEFAULT_INLINE_MAX);
        let idle = std::env::var("KRUN_FS_INLINE_IDLE_US")
            .ok()
            .and_then(|v| v.parse().ok())
            .map_or(DEFAULT_INLINE_IDLE, Duration::from_micros);
        match std::env::var("KRUN_FS_INLINE").as_deref() {
            Ok("0") => Self::new(0, Duration::ZERO),
            Ok("2") => Self::new(max, Duration::ZERO),
            _ => Self::new(max, idle),
        }
    }

    pub fn new(max: usize, min_idle: Duration) -> Self {
        Self {
            max,
            min_idle_ns: min_idle.as_nanos() as u64,
            active: RwLock::new(None),
        }
    }

    pub fn enabled(&self) -> bool {
        self.max > 0
    }

    pub fn max(&self) -> usize {
        self.max
    }

    pub fn activate(&self, ctx: Arc<FsContext>, queues: Vec<Option<Arc<SharedQueue>>>) {
        *self.active.write().unwrap() = Some((ctx, queues));
    }

    /// Waits for vCPU threads still serving requests, then leaves every queue to the workers.
    pub fn deactivate(&self) {
        *self.active.write().unwrap() = None;
    }

    /// Handles the guest's notification for queue `index`; false leaves it to the worker. Requests
    /// beyond the limit go to the worker too, so a burst cannot hold the vCPU for long.
    pub fn notify(&self, index: u32) -> bool {
        let active = self.active.read().unwrap();
        let Some((ctx, queues)) = active.as_ref() else {
            return false;
        };
        let Some(Some(sq)) = queues.get(index as usize) else {
            return false;
        };
        let last = sq.last_served.load(Ordering::Relaxed);
        if last != 0 && now_ns().saturating_sub(last) < self.min_idle_ns {
            return false;
        }
        // Whoever holds the lock serves the queue to empty before re-enabling notifications, or
        // the worker gets the eventfd from the caller, so a busy queue loses no request.
        let Ok(mut queue) = sq.queue.try_lock() else {
            return false;
        };
        let mut budget = self.max;
        loop {
            queue.disable_notification(&ctx.mem).unwrap();
            let (served, deferred) = ctx.process_queue(&mut queue, budget, true);
            budget -= served;
            sq.mark_served();
            if !queue.enable_notification(&ctx.mem).unwrap() {
                return true;
            }
            // Nothing served from a ring that is not empty (a bad head index, or a request that
            // came in just now) must not spin on the vCPU.
            if budget == 0 || deferred || served == 0 {
                drop(queue);
                let _ = sq.evt.write(1);
                return true;
            }
        }
    }
}

const DEFAULT_INLINE_MAX: usize = 16;
const DEFAULT_INLINE_IDLE: Duration = Duration::from_micros(10);

pub struct FsWorker {
    queue: Arc<SharedQueue>,
    ctx: Arc<FsContext>,
    stop_fd: EventFd,
    poll: bool,
}

impl FsWorker {
    /// Builds the file system server that all workers of a device share.
    pub fn server(
        passthrough_cfg: Option<passthrough::Config>,
        read_only: bool,
        virtual_entries: Vec<VirtualDirEntry>,
    ) -> Result<Arc<FsServer>, io::Error> {
        let inode_alloc = Arc::new(InodeAllocator::new());
        let server = match passthrough_cfg {
            Some(cfg) if read_only => {
                let inner = PassthroughFsRo::new(cfg, inode_alloc.clone())?;
                FsServer::ReadOnly(Server::new(AugmentFs::new(
                    inner,
                    &inode_alloc,
                    virtual_entries,
                )))
            }
            Some(cfg) => {
                let inner = PassthroughFs::new(cfg, inode_alloc.clone())?;
                FsServer::ReadWrite(Server::new(AugmentFs::new(
                    inner,
                    &inode_alloc,
                    virtual_entries,
                )))
            }
            None => FsServer::Null(Server::new(AugmentFs::new(
                NullFs,
                &inode_alloc,
                virtual_entries,
            ))),
        };
        Ok(Arc::new(server))
    }

    /// A worker for `queue`; with `poll` it keeps polling the queue for a while after each burst.
    pub fn new(queue: Arc<SharedQueue>, ctx: Arc<FsContext>, stop_fd: EventFd, poll: bool) -> Self {
        Self {
            queue,
            ctx,
            stop_fd,
            poll,
        }
    }

    pub fn run(self) -> thread::JoinHandle<()> {
        thread::Builder::new()
            .name("fs worker".into())
            .spawn(|| self.work())
            .unwrap()
    }

    fn work(mut self) {
        let stop_ev_fd = self.stop_fd.as_raw_fd();

        let epoll = Epoll::new().unwrap();

        let _ = epoll.ctl(
            ControlOperation::Add,
            self.queue.evt.as_raw_fd(),
            &EpollEvent::new(EventSet::IN, 0),
        );
        let _ = epoll.ctl(
            ControlOperation::Add,
            stop_ev_fd,
            &EpollEvent::new(EventSet::IN, u64::MAX),
        );

        loop {
            let mut epoll_events = vec![EpollEvent::new(EventSet::empty(), 0); 32];
            match epoll.wait(epoll_events.len(), -1, epoll_events.as_mut_slice()) {
                Ok(ev_cnt) => {
                    for event in &epoll_events[0..ev_cnt] {
                        let event_set = event.event_set();
                        match (event_set, event.data()) {
                            // The device drains the stop eventfd once every worker has seen it.
                            (EventSet::IN, u64::MAX) => {
                                debug!("stopping worker thread");
                                return;
                            }
                            (EventSet::IN, 0) => self.handle_event(),
                            (_, data) => {
                                log::warn!("Received unknown event: {event_set:?} for {data}");
                            }
                        }
                    }
                }
                Err(e) => {
                    debug!("failed to consume muxer epoll event: {e}");
                }
            }
        }
    }

    fn handle_event(&mut self) {
        let sq = &self.queue;
        if let Err(e) = sq.evt.read() {
            error!("Failed to get queue event: {e:?}");
        }

        let mem = &self.ctx.mem;
        let mut queue = sq.queue.lock().unwrap();
        loop {
            queue.disable_notification(mem).unwrap();

            self.ctx.process_queue(&mut queue, usize::MAX, false);
            if self.poll {
                self.poll_queue(&mut queue);
            }

            if !queue.enable_notification(mem).unwrap() {
                break;
            }
        }
        sq.mark_served();
    }

    fn poll_queue(&self, queue: &mut Queue) {
        let mut deadline = Instant::now() + POLL_TIME;
        while Instant::now() < deadline {
            if queue.is_empty(&self.ctx.mem) {
                std::hint::spin_loop();
                continue;
            }
            self.ctx.process_queue(queue, usize::MAX, false);
            deadline = Instant::now() + POLL_TIME;
        }
    }
}

#[cfg(test)]
mod tests {
    use utils::eventfd::EFD_NONBLOCK;
    use vm_memory::GuestAddress;

    use super::super::fuse::Opcode;
    use super::*;
    use crate::legacy::DummyIrqChip;
    use crate::virtio::queue::tests::VirtQueue;
    use crate::virtio::queue::{VIRTQ_DESC_F_NEXT, VIRTQ_DESC_F_WRITE};

    fn setup(
        mem: &GuestMemoryMmap,
        max: usize,
        min_idle: Duration,
    ) -> (VirtQueue<'_>, Arc<SharedQueue>, InlineQueues) {
        let vq = VirtQueue::new(GuestAddress(0), mem, 16);
        let evt = Arc::new(EventFd::new(EFD_NONBLOCK).unwrap());
        let sq = Arc::new(SharedQueue::new(vq.create_queue(), evt));
        let inline = InlineQueues::new(max, min_idle);
        inline.activate(context(mem), vec![None, Some(sq.clone())]);
        (vq, sq, inline)
    }

    fn context(mem: &GuestMemoryMmap) -> Arc<FsContext> {
        Arc::new(FsContext {
            interrupt: InterruptTransport::new(DummyIrqChip::new().into(), "fs".into()).unwrap(),
            mem: mem.clone(),
            allow_idmap: false,
            shm_region: None,
            server: FsWorker::server(None, false, Vec::new()).unwrap(),
            exit_code: Arc::new(AtomicI32::new(0)),
            #[cfg(target_os = "macos")]
            map_sender: None,
        })
    }

    /// Queues `n` STATFS requests (header only) the way the guest does.
    fn add_requests(mem: &GuestMemoryMmap, vq: &VirtQueue, n: u16) {
        add_ops(mem, vq, &vec![Opcode::Statfs; n.into()]);
    }

    fn add_ops(mem: &GuestMemoryMmap, vq: &VirtQueue, ops: &[Opcode]) {
        let len = std::mem::size_of::<InHeader>() as u32;
        add_sized_ops(
            mem,
            vq,
            &ops.iter().map(|&op| (op, len)).collect::<Vec<_>>(),
        );
    }

    /// Queues requests whose header claims `len` bytes; only the header is in guest memory.
    fn add_sized_ops(mem: &GuestMemoryMmap, vq: &VirtQueue, ops: &[(Opcode, u32)]) {
        for (&(op, len), i) in ops.iter().zip(vq.avail.idx.get()..) {
            let (d, buf) = (2 * i, 0x10000 + u64::from(i) * 0x1000);
            let hdr = InHeader {
                len,
                opcode: op as u32,
                unique: u64::from(i) + 1,
                ..Default::default()
            };
            mem.write_obj(hdr, GuestAddress(buf)).unwrap();
            let hlen = std::mem::size_of::<InHeader>() as u32;
            vq.dtable[d as usize].set(buf, hlen, VIRTQ_DESC_F_NEXT, d + 1);
            vq.dtable[d as usize + 1].set(buf + 0x800, 0x400, VIRTQ_DESC_F_WRITE, 0);
            let idx = vq.avail.idx.get();
            vq.avail.ring[usize::from(idx % vq.size())].set(d);
            std::sync::atomic::fence(Ordering::Release);
            vq.avail.idx.set(idx + 1);
        }
    }

    fn mem() -> GuestMemoryMmap {
        GuestMemoryMmap::from_ranges(&[(GuestAddress(0), 0x40000)]).unwrap()
    }

    #[test]
    fn inline_serves_the_queue_without_waking_the_worker() {
        let mem = mem();
        let (vq, sq, inline) = setup(&mem, 16, Duration::ZERO);
        add_requests(&mem, &vq, 3);
        assert!(inline.notify(1));
        assert_eq!(vq.used.idx.get(), 3);
        assert!(vq.used.ring[0].get().len > 0);
        assert!(sq.evt.read().is_err());
    }

    #[test]
    fn inline_leaves_hiprio_busy_and_inactive_queues_to_the_worker() {
        let mem = mem();
        let (vq, sq, inline) = setup(&mem, 16, Duration::ZERO);
        add_requests(&mem, &vq, 1);
        assert!(!inline.notify(0));
        assert!(!inline.notify(7));
        let held = sq.queue.lock().unwrap();
        assert!(!inline.notify(1));
        drop(held);
        assert_eq!(vq.used.idx.get(), 0);
        inline.deactivate();
        assert!(!inline.notify(1));
        assert_eq!(vq.used.idx.get(), 0);
    }

    #[test]
    fn adaptive_inline_leaves_a_busy_stream_to_the_worker() {
        let mem = mem();
        let (vq, _sq, inline) = setup(&mem, 16, Duration::from_secs(60));
        add_requests(&mem, &vq, 1);
        // Never served yet.
        assert!(inline.notify(1));
        add_requests(&mem, &vq, 1);
        // Right after the previous request.
        assert!(!inline.notify(1));
        assert_eq!(vq.used.idx.get(), 1);
    }

    #[test]
    fn inline_leaves_asynchronous_requests_to_the_worker() {
        let mem = mem();
        let (vq, sq, inline) = setup(&mem, 16, Duration::ZERO);
        add_ops(
            &mem,
            &vq,
            &[Opcode::Statfs, Opcode::Release, Opcode::Statfs],
        );
        assert!(inline.notify(1));
        assert_eq!(vq.used.idx.get(), 1);
        assert_eq!(sq.evt.read().unwrap(), 1);
        assert_eq!(sq.queue.lock().unwrap().len(&mem), 2);
    }

    #[test]
    fn inline_leaves_large_writes_to_the_worker() {
        let mem = mem();
        let (vq, sq, inline) = setup(&mem, 16, Duration::ZERO);
        let small = INLINE_WRITE_MAX as u32;
        add_sized_ops(
            &mem,
            &vq,
            &[(Opcode::Write, small), (Opcode::Write, small + 1)],
        );
        assert!(inline.notify(1));
        assert_eq!(vq.used.idx.get(), 1);
        assert_eq!(sq.evt.read().unwrap(), 1);
    }

    #[test]
    fn inline_hands_a_bad_head_index_to_the_worker() {
        let mem = mem();
        let (vq, sq, inline) = setup(&mem, 16, Duration::ZERO);
        vq.avail.ring[0].set(99);
        vq.avail.idx.set(1);
        assert!(inline.notify(1));
        assert_eq!(vq.used.idx.get(), 0);
        assert_eq!(sq.evt.read().unwrap(), 1);
    }

    #[test]
    fn inline_completes_a_request_with_bad_buffers_empty() {
        let mem = mem();
        let (vq, _sq, inline) = setup(&mem, 16, Duration::ZERO);
        add_requests(&mem, &vq, 2);
        vq.dtable[1].set(0x10_0000, 0x400, VIRTQ_DESC_F_WRITE, 0);
        assert!(inline.notify(1));
        assert_eq!(vq.used.idx.get(), 2);
        assert_eq!(vq.used.ring[0].get().len, 0);
        assert!(vq.used.ring[1].get().len > 0);
    }

    // With EVENT_IDX the guest kicks only once the device's avail_event says so: it must point at
    // the first request the device has not taken, or a deferred request waits forever.
    #[test]
    fn event_idx_asks_for_a_kick_at_the_next_request_after_inline_serving() {
        let mem = mem();
        for (max, ops, served) in [
            (16, vec![Opcode::Statfs; 3], 3),
            (2, vec![Opcode::Statfs; 3], 2),
            (16, vec![Opcode::Statfs, Opcode::Read, Opcode::Statfs], 1),
        ] {
            let (vq, sq, inline) = setup(&mem, max, Duration::ZERO);
            sq.queue.lock().unwrap().set_event_idx(true);
            add_ops(&mem, &vq, &ops);
            assert!(inline.notify(1));
            assert_eq!(vq.used.idx.get(), served);
            assert_eq!(vq.used.event.get(), served, "{ops:?} with budget {max}");
        }
    }

    #[test]
    fn inline_and_worker_serve_every_request_exactly_once() {
        const N: u16 = 1000;
        let mem =
            GuestMemoryMmap::from_ranges(&[(GuestAddress(0), 0x10000 + 0x1000 * 1024)]).unwrap();
        let vq = VirtQueue::new(GuestAddress(0), &mem, 2048);
        let mut queue = vq.create_queue();
        queue.set_event_idx(true);
        let sq = Arc::new(SharedQueue::new(
            queue,
            Arc::new(EventFd::new(EFD_NONBLOCK).unwrap()),
        ));
        let ctx = context(&mem);
        let inline = Arc::new(InlineQueues::new(16, Duration::ZERO));
        inline.activate(ctx.clone(), vec![None, Some(sq.clone())]);
        let stop = EventFd::new(EFD_NONBLOCK).unwrap();
        let worker = FsWorker::new(sq.clone(), ctx, stop.try_clone().unwrap(), true).run();
        // Kicks go to whichever of four vCPU threads is free; one the inline path declines goes
        // to the worker's eventfd, as the MMIO bus does.
        let (kick, kicks) = crossbeam_channel::unbounded::<()>();
        let vcpus: Vec<_> = (0..4)
            .map(|_| {
                let (kicks, inline, sq) = (kicks.clone(), inline.clone(), sq.clone());
                thread::spawn(move || {
                    for () in kicks {
                        if !inline.notify(1) {
                            sq.evt.write(1).unwrap();
                        }
                    }
                })
            })
            .collect();

        for old in 0..N {
            add_requests(&mem, &vq, 1);
            std::sync::atomic::fence(Ordering::SeqCst);
            // vring_need_event() for one new request.
            if vq.used.event.get() == old {
                kick.send(()).unwrap();
            }
        }
        let deadline = Instant::now() + Duration::from_secs(10);
        while vq.used.idx.get() != N && Instant::now() < deadline {
            thread::sleep(Duration::from_millis(1));
        }
        drop(kick);
        vcpus.into_iter().for_each(|t| t.join().unwrap());
        stop.write(1).unwrap();
        worker.join().unwrap();

        assert_eq!(vq.used.idx.get(), N);
        let mut heads: Vec<u32> = (0..N).map(|i| vq.used.ring[i as usize].get().id).collect();
        heads.sort_unstable();
        assert_eq!(heads, (0..u32::from(N)).map(|i| 2 * i).collect::<Vec<_>>());
    }

    #[test]
    fn inline_hands_requests_beyond_the_limit_to_the_worker() {
        let mem = mem();
        let (vq, sq, inline) = setup(&mem, 2, Duration::ZERO);
        add_requests(&mem, &vq, 3);
        assert!(inline.notify(1));
        assert_eq!(vq.used.idx.get(), 2);
        assert_eq!(sq.evt.read().unwrap(), 1);
        assert!(!sq.queue.lock().unwrap().is_empty(&mem));
    }
}
