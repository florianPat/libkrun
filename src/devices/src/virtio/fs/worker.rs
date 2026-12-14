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
use super::fuse::{InHeader, Opcode};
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
    fn process_queue(
        &self,
        queue: &mut Queue,
        limit: usize,
        inline: bool,
        stats: &mut super::profile::Stats,
    ) -> (usize, bool) {
        let profile = super::profile::enabled();
        let mut served = 0;
        while served < limit {
            let Some(head) = queue.pop(&self.mem) else {
                break;
            };
            if inline && !serve_inline(&self.mem, &head) {
                queue.undo_pop();
                return (served, true);
            }
            served += 1;
            let t0 = if profile { super::profile::now_ns() } else { 0 };
            let reader = Reader::new(&self.mem, head.clone())
                .map_err(FsError::QueueReader)
                .unwrap();
            let writer = Writer::new(&self.mem, head.clone())
                .map_err(FsError::QueueWriter)
                .unwrap();

            let len = match self.server.handle_message(
                reader,
                writer,
                self.allow_idmap,
                &self.shm_region,
                &self.exit_code,
                #[cfg(target_os = "macos")]
                &self.map_sender,
            ) {
                Ok(len) => len,
                Err(e) => {
                    error!("error handling message: {e:?}");
                    0
                }
            };

            let t1 = if profile { super::profile::now_ns() } else { 0 };
            if let Err(e) = queue.add_used(&self.mem, head.index, len as u32) {
                error!("failed to add used elements to the queue: {e:?}");
            }

            if queue.needs_notification(&self.mem).unwrap() {
                self.interrupt.signal_used_queue();
            }
            if profile {
                let t2 = super::profile::now_ns();
                stats.served(t1 - t0);
                stats.signaled(t2 - t1);
            }
        }
        (served, false)
    }
}

/// Whether a vCPU should serve this request itself. The guest sends asynchronous requests (RELEASE,
/// readahead READ) while holding a spinlock that its other vCPUs then spin on, and data, sync and
/// lock requests take long; those go to the worker, as do requests the guest does not poll for.
fn serve_inline(mem: &GuestMemoryMmap, head: &DescriptorChain) -> bool {
    if (head.len as usize) < std::mem::size_of::<InHeader>() {
        return true;
    }
    let Ok(h) = mem.read_obj::<InHeader>(head.addr) else {
        return true;
    };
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

/// Serves request queues on the vCPU thread that notified them, as long as no other thread is
/// serving the same queue, at most `KRUN_FS_INLINE_MAX` requests per notification.
///
/// By default (`KRUN_FS_INLINE=1`) it does so only for a queue that has been idle for at least
/// `KRUN_FS_INLINE_IDLE_US` (default 10): a request that follows the previous one more closely goes
/// to the worker, which then polls for the rest of the burst. Serving on the vCPU adds the request's
/// service time to the guest's MMIO exit, which a polling worker overlaps with it; it saves the
/// wakeup of a sleeping worker.
/// `KRUN_FS_INLINE=2` serves every notification inline, `KRUN_FS_INLINE=0` none.
#[derive(Default)]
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
            super::profile::INLINE_RECENT.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
            return false;
        }
        // Whoever holds the lock serves the queue to empty before re-enabling notifications, or
        // the worker gets the eventfd from the caller, so a busy queue loses no request.
        let Ok(mut queue) = sq.queue.try_lock() else {
            super::profile::INLINE_BUSY.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
            return false;
        };
        super::profile::INLINE_STATS.with_borrow_mut(|stats| {
            let mut budget = self.max;
            loop {
                queue.disable_notification(&ctx.mem).unwrap();
                let (served, deferred) = ctx.process_queue(&mut queue, budget, true, stats);
                budget -= served;
                sq.mark_served();
                if !queue.enable_notification(&ctx.mem).unwrap() {
                    break;
                }
                if budget == 0 || deferred {
                    drop(queue);
                    super::profile::INLINE_HANDOFF
                        .fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                    let _ = sq.evt.write(1);
                    break;
                }
            }
            if super::profile::enabled() {
                stats.maybe_print_inline(super::profile::now_ns());
            }
        });
        true
    }
}

const DEFAULT_INLINE_MAX: usize = 16;
const DEFAULT_INLINE_IDLE: Duration = Duration::from_micros(10);

pub struct FsWorker {
    queues: Vec<Arc<SharedQueue>>,
    ctx: Arc<FsContext>,
    stop_fd: EventFd,
    stats: super::profile::Stats,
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

    pub fn new(queues: Vec<Arc<SharedQueue>>, ctx: Arc<FsContext>, stop_fd: EventFd) -> Self {
        Self {
            queues,
            ctx,
            stop_fd,
            stats: Default::default(),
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

        for (index, sq) in self.queues.iter().enumerate() {
            let _ = epoll.ctl(
                ControlOperation::Add,
                sq.evt.as_raw_fd(),
                &EpollEvent::new(EventSet::IN, index as u64),
            );
        }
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
                            (EventSet::IN, index) if (index as usize) < self.queues.len() => {
                                self.handle_event(index as usize);
                            }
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

    fn handle_event(&mut self, queue_index: usize) {
        debug!("Fs: queue event: {queue_index}");
        let profile = super::profile::enabled();
        if profile {
            self.stats.wake(super::profile::now_ns());
        }
        let sq = self.queues[queue_index].clone();
        if let Err(e) = sq.evt.read() {
            error!("Failed to get queue event: {e:?}");
        }

        let ctx = self.ctx.clone();
        let mem = &ctx.mem;
        let mut queue = sq.queue.lock().unwrap();
        loop {
            queue.disable_notification(mem).unwrap();

            self.ctx
                .process_queue(&mut queue, usize::MAX, false, &mut self.stats);
            self.poll_queue(&mut queue);

            if !queue.enable_notification(mem).unwrap() {
                break;
            }
        }
        sq.mark_served();
        if profile {
            self.stats.maybe_print(super::profile::now_ns());
        }
    }

    fn poll_queue(&mut self, queue: &mut Queue) {
        let mut deadline = Instant::now() + POLL_TIME;
        while Instant::now() < deadline {
            if queue.is_empty(&self.ctx.mem) {
                std::hint::spin_loop();
                continue;
            }
            self.ctx
                .process_queue(queue, usize::MAX, false, &mut self.stats);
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
        let ctx = Arc::new(FsContext {
            interrupt: InterruptTransport::new(DummyIrqChip::new().into(), "fs".into()).unwrap(),
            mem: mem.clone(),
            allow_idmap: false,
            shm_region: None,
            server: FsWorker::server(None, false, Vec::new()).unwrap(),
            exit_code: Arc::new(AtomicI32::new(0)),
            #[cfg(target_os = "macos")]
            map_sender: None,
        });
        let inline = InlineQueues::new(max, min_idle);
        inline.activate(ctx, vec![None, Some(sq.clone())]);
        (vq, sq, inline)
    }

    /// Queues `n` STATFS requests (header only) the way the guest does.
    fn add_requests(mem: &GuestMemoryMmap, vq: &VirtQueue, n: u16) {
        add_ops(mem, vq, &vec![Opcode::Statfs; n.into()]);
    }

    fn add_ops(mem: &GuestMemoryMmap, vq: &VirtQueue, ops: &[Opcode]) {
        for (op, i) in ops.iter().zip(vq.avail.idx.get()..) {
            let (d, buf) = (2 * i, 0x10000 + u64::from(i) * 0x1000);
            let hdr = InHeader {
                len: std::mem::size_of::<InHeader>() as u32,
                opcode: *op as u32,
                unique: u64::from(i) + 1,
                ..Default::default()
            };
            mem.write_obj(hdr, GuestAddress(buf)).unwrap();
            vq.dtable[d as usize].set(buf, hdr.len, VIRTQ_DESC_F_NEXT, d + 1);
            vq.dtable[d as usize + 1].set(buf + 0x800, 0x400, VIRTQ_DESC_F_WRITE, 0);
            let idx = vq.avail.idx.get();
            vq.avail.ring[usize::from(idx) % 16].set(d);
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
