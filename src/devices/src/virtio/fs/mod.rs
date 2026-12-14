mod augment_fs;
mod device;
#[allow(dead_code)]
mod filesystem;
pub mod fuse;
mod inode_alloc;
#[allow(dead_code)]
mod multikey;
mod null_fs;
mod read_only;
mod server;
pub mod virtual_entry;
mod worker;

#[cfg(target_os = "linux")]
pub mod linux;
#[cfg(target_os = "linux")]
pub use linux::fs_utils;
#[cfg(target_os = "linux")]
pub use linux::passthrough;
#[cfg(target_os = "macos")]
pub mod macos;
#[cfg(target_os = "macos")]
pub use macos::fs_utils;
#[cfg(target_os = "macos")]
pub use macos::passthrough;

use super::bindings;
use super::descriptor_utils;

pub use self::defs::uapi::VIRTIO_ID_FS as TYPE_FS;
pub use self::device::Fs;
pub use self::filesystem::ExportTable;

mod defs {
    use super::super::QueueConfig;

    pub const FS_DEV_ID: &str = "virtio_fs";
    pub const MAX_REQUEST_QUEUES: usize = 16;
    pub const QUEUE_SIZE: u16 = 1024;
    pub static QUEUE_CONFIG: [QueueConfig; 1 + MAX_REQUEST_QUEUES] =
        [QueueConfig::new(QUEUE_SIZE); 1 + MAX_REQUEST_QUEUES];

    pub mod uapi {
        pub const VIRTIO_ID_FS: u32 = 26;
    }
}

use std::ffi::{FromBytesWithNulError, FromVecWithNulError};
use std::io;

use descriptor_utils::Error as DescriptorError;

#[derive(Debug)]
pub enum FsError {
    /// Failed to decode protocol messages.
    DecodeMessage(io::Error),
    /// Failed to encode protocol messages.
    EncodeMessage(io::Error),
    /// Failed to create event fd.
    EventFd(std::io::Error),
    /// The guest failed to send a require extensions.
    MissingExtension,
    /// One or more parameters are missing.
    MissingParameter,
    /// A C string parameter is invalid.
    InvalidCString(FromBytesWithNulError),
    InvalidCString2(FromVecWithNulError),
    /// The `len` field of the header is too small.
    InvalidHeaderLength,
    /// The `size` field of the `SetxattrIn` message does not match the length
    /// of the decoded value.
    InvalidXattrSize((u32, usize)),
    QueueReader(DescriptorError),
    QueueWriter(DescriptorError),
}

type Result<T> = std::result::Result<T, FsError>;

pub mod profile {
    // lab: per-request timing for virtio-fs, enabled with KRUN_FS_PROFILE=1.
    use std::sync::atomic::{AtomicU64, Ordering};
    use std::sync::OnceLock;
    use std::time::Instant;

    pub static NOTIFY_NS: AtomicU64 = AtomicU64::new(0);
    pub static WFI_WAITS: AtomicU64 = AtomicU64::new(0);
    pub static WFI_WAIT_NS: AtomicU64 = AtomicU64::new(0);
    pub static WFI_TIMEOUTS: AtomicU64 = AtomicU64::new(0);
    pub static WFI_NO_TIMEOUT: AtomicU64 = AtomicU64::new(0);
    pub static NOTIFY_CALLBACKS: AtomicU64 = AtomicU64::new(0);
    pub static NOTIFY_EVENTS: AtomicU64 = AtomicU64::new(0);
    pub static NOTIFY_MSGS: AtomicU64 = AtomicU64::new(0);
    pub static NOTIFY_CB_NS: AtomicU64 = AtomicU64::new(0);
    pub static INLINE_BUSY: AtomicU64 = AtomicU64::new(0);
    pub static INLINE_HANDOFF: AtomicU64 = AtomicU64::new(0);
    pub static INLINE_RECENT: AtomicU64 = AtomicU64::new(0);
    thread_local!(pub static INLINE_STATS: std::cell::RefCell<Stats> = std::cell::RefCell::new(Stats::default()));
    thread_local!(static LAST_OPCODE: std::cell::Cell<u32> = const { std::cell::Cell::new(0) });

    pub fn set_opcode(op: u32) {
        LAST_OPCODE.with(|c| c.set(op));
    }
    static START: OnceLock<Instant> = OnceLock::new();
    static ENABLED: OnceLock<bool> = OnceLock::new();

    pub fn enabled() -> bool {
        *ENABLED.get_or_init(|| std::env::var("KRUN_FS_PROFILE").as_deref() == Ok("1"))
    }

    pub fn now_ns() -> u64 {
        START.get_or_init(Instant::now).elapsed().as_nanos() as u64
    }

    pub fn mark_notify() {
        if enabled() {
            NOTIFY_NS.store(now_ns(), Ordering::Relaxed);
        }
    }

    #[derive(Default)]
    pub struct Stats {
        wakes: u64,
        wake_ns: u64,
        wake_max: u64,
        msgs: u64,
        signal_ns: u64,
        signals: u64,
        server: std::collections::BTreeMap<u32, (u64, u64)>,
        last_print: u64,
    }

    impl Stats {
        pub fn wake(&mut self, now: u64) {
            let n = NOTIFY_NS.load(Ordering::Relaxed);
            if n != 0 && now >= n {
                let d = now - n;
                self.wakes += 1;
                self.wake_ns += d;
                self.wake_max = self.wake_max.max(d);
            }
        }

        pub fn served(&mut self, ns: u64) {
            self.msgs += 1;
            let e = self
                .server
                .entry(LAST_OPCODE.with(|c| c.get()))
                .or_default();
            e.0 += 1;
            e.1 += ns;
        }

        pub fn signaled(&mut self, ns: u64) {
            self.signals += 1;
            self.signal_ns += ns;
        }

        /// Inline (vCPU thread) stats: same line format, wakes=0, plus the busy/handoff counters.
        pub fn maybe_print_inline(&mut self, now: u64) {
            if now - self.last_print < 5_000_000_000 || self.msgs == 0 {
                return;
            }
            log::warn!(
                "lab fs inline: msgs={} busy={} recent={} handoff={}",
                self.msgs,
                INLINE_BUSY.swap(0, Ordering::Relaxed),
                INLINE_RECENT.swap(0, Ordering::Relaxed),
                INLINE_HANDOFF.swap(0, Ordering::Relaxed)
            );
            self.maybe_print(now);
        }

        pub fn maybe_print(&mut self, now: u64) {
            if now - self.last_print < 5_000_000_000 || self.msgs == 0 {
                return;
            }
            let ops: Vec<String> = self
                .server
                .iter()
                .map(|(op, (c, ns))| format!("op{op}:{c}x{:.1}us", *ns as f64 / *c as f64 / 1e3))
                .collect();
            let waits = WFI_WAITS.swap(0, Ordering::Relaxed);
            log::warn!(
                "lab vcpu wfi: waits={} mean={:.1}us timeouts={} unbounded={}",
                waits,
                WFI_WAIT_NS.swap(0, Ordering::Relaxed) as f64 / waits.max(1) as f64 / 1e3,
                WFI_TIMEOUTS.swap(0, Ordering::Relaxed),
                WFI_NO_TIMEOUT.swap(0, Ordering::Relaxed)
            );
            log::warn!(
                "lab fs notify: callbacks={} events={} msgs={} cb_total={:.1}ms",
                NOTIFY_CALLBACKS.swap(0, Ordering::Relaxed),
                NOTIFY_EVENTS.swap(0, Ordering::Relaxed),
                NOTIFY_MSGS.swap(0, Ordering::Relaxed),
                NOTIFY_CB_NS.swap(0, Ordering::Relaxed) as f64 / 1e6
            );
            log::warn!(
                "lab fs profile: wakes={} wake_mean={:.1}us wake_max={:.1}us msgs={} msgs_per_wake={:.2} signal_mean={:.1}us server[{}]",
                self.wakes,
                self.wake_ns as f64 / self.wakes.max(1) as f64 / 1e3,
                self.wake_max as f64 / 1e3,
                self.msgs,
                self.msgs as f64 / self.wakes.max(1) as f64,
                self.signal_ns as f64 / self.signals.max(1) as f64 / 1e3,
                ops.join(" ")
            );
            *self = Stats {
                last_print: now,
                ..Default::default()
            };
        }
    }
}
