use crate::virtio::descriptor_utils::{Reader, Writer};

use super::super::DeviceQueue;
use super::device::{CacheType, DiskProperties};

use crate::virtio::InterruptTransport;
use std::io::{self, Write};
use std::os::fd::AsRawFd;
use std::fs::File;
use std::result;
use std::sync::mpsc::{sync_channel, SyncSender};
use std::sync::Arc;
use std::thread;
use std::time::{Duration, Instant};
use utils::epoll::{ControlOperation, Epoll, EpollEvent, EventSet};
use utils::eventfd::EventFd;
use virtio_bindings::virtio_blk::*;
use vm_memory::{ByteValued, GuestMemoryMmap};

#[allow(dead_code)]
#[derive(Debug)]
pub enum RequestError {
    Discarding(io::Error),
    DiscardingToZero(io::Error),
    FlushingToDisk(io::Error),
    InvalidDataLength,
    ReadingFromDescriptor(io::Error),
    WritingToDescriptor(io::Error),
    WritingZeroes(io::Error),
    UnknownRequest,
}

/// The request header represents the mandatory fields of each block device request.
///
/// A request header contains the following fields:
///   * request_type: an u32 value mapping to a read, write or flush operation.
///   * reserved: 32 bits are reserved for future extensions of the Virtio Spec.
///   * sector: an u64 value representing the offset where a read/write is to occur.
///
/// The header simplifies reading the request from memory as all request follow
/// the same memory layout.
#[derive(Copy, Clone, Default)]
#[repr(C)]
pub struct RequestHeader {
    request_type: u32,
    _reserved: u32,
    sector: u64,
}
// Safe because RequestHeader only contains plain data.
unsafe impl ByteValued for RequestHeader {}

#[derive(Copy, Clone, Default)]
#[repr(C)]
pub struct DiscardWriteData {
    sector: u64,
    num_sectors: u32,
    flags: u32,
}
// Safe because DiscardWriteData only contains plain data.
unsafe impl ByteValued for DiscardWriteData {}

pub struct BlockWorker {
    device_queue: DeviceQueue,
    interrupt: InterruptTransport,
    mem: GuestMemoryMmap,
    disk: DiskProperties,
    poll: Duration,
    readahead: Option<WriteReadahead>,
    lazy_sync: Option<LazySync>,
    stop_fd: EventFd,
}

/// Small writes that do not cover whole host pages make the host read the page first, synchronously (~90 µs on
/// APFS with 16 KiB pages when the page is not cached). For sequential streams of such writes (the ext4 journal,
/// database logs) this asks the host to read ahead asynchronously, so the read-modify-write finds the page cached.
struct WriteReadahead {
    file: Arc<File>,
    window: u64,
    // (end of the last write, end of the advised range, last use) per stream
    streams: [(u64, u64, u64); 4],
    tick: u64,
}

impl WriteReadahead {
    const SMALL_WRITE: u64 = 16 << 10;

    fn new(file: Option<Arc<File>>) -> Option<Self> {
        let kib: u64 = std::env::var("KRUN_BLK_WRITE_RA_KB").ok()?.parse().ok()?;
        Some(Self {
            file: file.filter(|_| kib > 0)?,
            window: kib << 10,
            streams: [(u64::MAX, 0, 0); 4],
            tick: 0,
        })
    }

    fn note_write(&mut self, offset: u64, len: u64) {
        if len >= Self::SMALL_WRITE {
            return;
        }
        self.tick += 1;
        let end = offset + len;
        let Some(s) = self.streams.iter_mut().find(|s| s.0 == offset) else {
            let lru = self.streams.iter_mut().min_by_key(|s| s.2).unwrap();
            *lru = (end, end, self.tick);
            return;
        };
        s.0 = end;
        s.2 = self.tick;
        if end + self.window / 2 > s.1 {
            let start = end.max(s.1);
            s.1 = end + self.window;
            #[cfg(target_os = "macos")]
            {
                let ra = libc::radvisory {
                    ra_offset: start as libc::off_t,
                    ra_count: (s.1 - start) as libc::c_int,
                };
                // Advisory only: a failure leaves the write path as it was.
                unsafe { libc::fcntl(self.file.as_raw_fd(), libc::F_RDADVISE, &ra) };
            }
            #[cfg(not(target_os = "macos"))]
            let _ = start;
        }
    }
}

/// Syncs the image in the background, at most `delay` after a FLUSH that was completed without waiting for it. A crash
/// of the host can then lose or reorder the writes since the last sync, which can damage the guest's file system.
struct LazySync(SyncSender<()>);

impl LazySync {
    fn from_env(file: &Option<Arc<File>>) -> Option<Self> {
        let ms: u64 = std::env::var("KRUN_BLK_LAZY_SYNC_MS").ok()?.parse().ok()?;
        let file = file.clone().filter(|_| ms > 0)?;
        Self::new(Duration::from_millis(ms), move || file.sync_all())
    }

    fn new(delay: Duration, sync: impl Fn() -> io::Result<()> + Send + 'static) -> Option<Self> {
        let (tx, rx) = sync_channel(1);
        thread::Builder::new()
            .name("block sync".into())
            .spawn(move || {
                while rx.recv().is_ok() {
                    thread::sleep(delay);
                    // Before the sync: a FLUSH that arrives while it runs needs another one.
                    let _ = rx.try_recv();
                    if let Err(e) = sync() {
                        error!("background sync of the disk image failed: {e}");
                    }
                }
            })
            .ok()?;
        Some(Self(tx))
    }

    fn request(&self) {
        // A full channel means that a sync is already due.
        let _ = self.0.try_send(());
    }
}

impl BlockWorker {
    pub fn new(
        device_queue: DeviceQueue,
        interrupt: InterruptTransport,
        mem: GuestMemoryMmap,
        disk: DiskProperties,
        raw_file: Option<Arc<File>>,
        stop_fd: EventFd,
    ) -> Self {
        Self {
            device_queue,
            interrupt,
            mem,
            disk,
            poll: Duration::from_micros(
                std::env::var("KRUN_BLK_POLL_US")
                    .ok()
                    .and_then(|v| v.parse().ok())
                    .unwrap_or(0),
            ),
            lazy_sync: LazySync::from_env(&raw_file),
            readahead: WriteReadahead::new(raw_file),
            stop_fd,
        }
    }

    pub fn run(self) -> thread::JoinHandle<()> {
        thread::Builder::new()
            .name("block worker".into())
            .spawn(|| self.work())
            .unwrap()
    }

    fn work(mut self) {
        let virtq_ev_fd = self.device_queue.event.as_raw_fd();
        let stop_ev_fd = self.stop_fd.as_raw_fd();

        let epoll = Epoll::new().unwrap();

        let _ = epoll.ctl(
            ControlOperation::Add,
            virtq_ev_fd,
            &EpollEvent::new(EventSet::IN, virtq_ev_fd as u64),
        );

        let _ = epoll.ctl(
            ControlOperation::Add,
            stop_ev_fd,
            &EpollEvent::new(EventSet::IN, stop_ev_fd as u64),
        );

        loop {
            let mut epoll_events = vec![EpollEvent::new(EventSet::empty(), 0); 32];
            match epoll.wait(epoll_events.len(), -1, epoll_events.as_mut_slice()) {
                Ok(ev_cnt) => {
                    for event in &epoll_events[0..ev_cnt] {
                        let source = event.fd();
                        let event_set = event.event_set();
                        match event_set {
                            EventSet::IN if source == virtq_ev_fd => {
                                self.process_queue_event();
                            }
                            EventSet::IN if source == stop_ev_fd => {
                                debug!("stopping worker thread");
                                let _ = self.stop_fd.read();
                                return;
                            }
                            _ => {
                                log::warn!(
                                    "Received unknown event: {event_set:?} from fd: {source:?}"
                                );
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

    fn process_queue_event(&mut self) {
        if let Err(e) = self.device_queue.event.read() {
            error!("Failed to get queue event: {e:?}");
        } else {
            self.process_virtio_queues();
        }
    }

    /// Process device virtio queue(s).
    fn process_virtio_queues(&mut self) {
        let mem = self.mem.clone();
        loop {
            self.device_queue.queue.disable_notification(&mem).unwrap();

            self.process_queue(&mem);
            self.poll_queue(&mem);

            if !self.device_queue.queue.enable_notification(&mem).unwrap() {
                break;
            }
        }
    }

    /// Keeps serving while the driver submits within the poll window: the next request of a
    /// dependent chain (data, journal, FLUSH, commit) then needs neither a kick nor a wakeup.
    fn poll_queue(&mut self, mem: &GuestMemoryMmap) {
        let mut deadline = Instant::now() + self.poll;
        while Instant::now() < deadline {
            if self.device_queue.queue.is_empty(mem) {
                std::hint::spin_loop();
                continue;
            }
            self.process_queue(mem);
            deadline = Instant::now() + self.poll;
        }
    }

    fn process_queue(&mut self, mem: &GuestMemoryMmap) {
        while let Some(head) = self.device_queue.queue.pop(mem) {
            let mut reader = match Reader::new(mem, head.clone()) {
                Ok(r) => r,
                Err(e) => {
                    error!("invalid descriptor chain: {e:?}");
                    continue;
                }
            };
            let mut writer = match Writer::new(mem, head.clone()) {
                Ok(r) => r,
                Err(e) => {
                    error!("invalid descriptor chain: {e:?}");
                    continue;
                }
            };
            let request_header: RequestHeader = match reader.read_obj() {
                Ok(h) => h,
                Err(e) => {
                    error!("invalid request header: {e:?}");
                    continue;
                }
            };

            let (status, len): (u8, usize) =
                match self.process_request(request_header, &mut reader, &mut writer) {
                    Ok(l) => (VIRTIO_BLK_S_OK.try_into().unwrap(), l),
                    Err(e) => {
                        error!("error processing request: {e:?}");
                        (VIRTIO_BLK_S_IOERR.try_into().unwrap(), 0)
                    }
                };

            if let Err(e) = writer.write_obj(status) {
                error!("Failed to write virtio block status: {e:?}")
            }

            if let Err(e) = self
                .device_queue
                .queue
                .add_used(mem, head.index, len as u32)
            {
                error!("failed to add used elements to the queue: {e:?}");
            }

            if self.device_queue.queue.needs_notification(mem).unwrap() {
                if let Err(e) = self.interrupt.try_signal_used_queue() {
                    error!("error signalling queue: {e:?}");
                }
            }
        }
    }

    fn process_request(
        &mut self,
        request_header: RequestHeader,
        reader: &mut Reader,
        writer: &mut Writer,
    ) -> result::Result<usize, RequestError> {
        match request_header.request_type {
            VIRTIO_BLK_T_IN => {
                let data_len = writer.available_bytes() - 1;
                if !data_len.is_multiple_of(512) {
                    Err(RequestError::InvalidDataLength)
                } else {
                    writer
                        .write_from_at(&self.disk, data_len, sector_offset(request_header.sector)?)
                        .map_err(RequestError::WritingToDescriptor)
                }
            }
            VIRTIO_BLK_T_OUT => {
                let data_len = reader.available_bytes();
                if !data_len.is_multiple_of(512) {
                    Err(RequestError::InvalidDataLength)
                } else {
                    let offset = sector_offset(request_header.sector)?;
                    let n = reader
                        .read_to_at(&self.disk, data_len, offset)
                        .map_err(RequestError::ReadingFromDescriptor)?;
                    if let Some(ra) = &mut self.readahead {
                        ra.note_write(offset, n as u64);
                    }
                    Ok(n)
                }
            }
            VIRTIO_BLK_T_FLUSH => match self.disk.cache_type() {
                CacheType::Writeback => {
                    let diskfile = self.disk.file.lock().unwrap();
                    diskfile.flush().map_err(RequestError::FlushingToDisk)?;
                    match &self.lazy_sync {
                        Some(lazy) => lazy.request(),
                        None => diskfile.sync().map_err(RequestError::FlushingToDisk)?,
                    }
                    Ok(0)
                }
                CacheType::Unsafe => Ok(0),
            },
            VIRTIO_BLK_T_GET_ID => {
                let data_len = writer.available_bytes();
                let disk_id = self.disk.image_id();
                if data_len < disk_id.len() {
                    Err(RequestError::InvalidDataLength)
                } else {
                    writer
                        .write_all(disk_id)
                        .map_err(RequestError::WritingToDescriptor)?;
                    Ok(disk_id.len())
                }
            }
            VIRTIO_BLK_T_DISCARD => {
                let discard_write_data: DiscardWriteData = reader
                    .read_obj()
                    .map_err(RequestError::ReadingFromDescriptor)?;
                self.disk
                    .file
                    .lock()
                    .unwrap()
                    .discard_to_any(
                        sector_offset(discard_write_data.sector)?,
                        discard_write_data.num_sectors as u64 * 512,
                    )
                    .map_err(RequestError::Discarding)?;
                Ok(0)
            }
            VIRTIO_BLK_T_WRITE_ZEROES => {
                let discard_write_data: DiscardWriteData = reader
                    .read_obj()
                    .map_err(RequestError::ReadingFromDescriptor)?;
                let unmap = (discard_write_data.flags & VIRTIO_BLK_WRITE_ZEROES_FLAG_UNMAP) != 0;
                if unmap {
                    self.disk
                        .file
                        .lock()
                        .unwrap()
                        .discard_to_zero(
                            sector_offset(discard_write_data.sector)?,
                            discard_write_data.num_sectors as u64 * 512,
                        )
                        .map_err(RequestError::DiscardingToZero)?;
                } else {
                    self.disk
                        .file
                        .lock()
                        .unwrap()
                        .write_zeroes(
                            sector_offset(discard_write_data.sector)?,
                            discard_write_data.num_sectors as u64 * 512,
                        )
                        .map_err(RequestError::WritingZeroes)?;
                }
                Ok(0)
            }
            _ => Err(RequestError::UnknownRequest),
        }
    }
}

fn sector_offset(sector: u64) -> result::Result<u64, RequestError> {
    sector
        .checked_mul(512)
        .ok_or(RequestError::InvalidDataLength)
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::sync::atomic::{AtomicUsize, Ordering};

    #[test]
    fn sector_offset_overflow_is_rejected() {
        assert!(matches!(sector_offset((1 << 55) - 1), Ok(o) if o == u64::MAX - 511));
        // 2^55 * 512 wraps to 0.
        assert!(matches!(
            sector_offset(1 << 55),
            Err(RequestError::InvalidDataLength)
        ));
    }

    #[test]
    fn readahead_follows_a_stream_between_random_writes() {
        let mut ra = WriteReadahead {
            file: Arc::new(File::open("/dev/null").unwrap()),
            window: 256 << 10,
            streams: [(u64::MAX, 0, 0); 4],
            tick: 0,
        };
        let mut off = 1 << 30;
        for i in 0..100u64 {
            ra.note_write(off, 8192);
            off += 8192;
            ra.note_write(i * 7919 * 4096, 4096);
        }
        let s = ra.streams.iter().find(|s| s.0 == off).expect("stream lost");
        assert!(s.1 > off && s.1 <= off + (256 << 10));
        ra.note_write(off, 64 << 10);
        assert!(ra.streams.iter().any(|s| s.0 == off), "large writes are ignored");
    }

    #[test]
    fn lazy_sync_merges_requests_and_never_drops_the_last() {
        let syncs = Arc::new(AtomicUsize::new(0));
        let count = syncs.clone();
        let lazy = LazySync::new(Duration::from_millis(50), move || {
            count.fetch_add(1, Ordering::SeqCst);
            Ok(())
        })
        .unwrap();
        for _ in 0..100 {
            lazy.request();
        }
        thread::sleep(Duration::from_millis(300));
        assert!((1..=2).contains(&syncs.load(Ordering::SeqCst)));

        let before = syncs.load(Ordering::SeqCst);
        lazy.request();
        thread::sleep(Duration::from_millis(300));
        assert_eq!(syncs.load(Ordering::SeqCst), before + 1);
    }
}
