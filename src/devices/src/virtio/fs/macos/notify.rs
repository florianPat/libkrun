//! Tells the guest about changes made on the host, so it can cache attributes and entries for long.
//!
//! An FSEvents stream on the shared directory turns host changes into FUSE `INVAL_INODE` and
//! `INVAL_ENTRY` notifications for the inodes the guest knows. They go, as raw FUSE messages, to
//! whoever connects to a Unix socket: krunkit's vsock bridge forwards a guest agent's connection
//! there, and the agent hands each message to the guest's virtio-fs connection. Changes the guest
//! makes through this process are not reported back (`IgnoreSelf`).
//!
//! Long attribute and entry timeouts are only safe while an agent is connected, so the file system
//! caps them at one second whenever none is.

use std::collections::HashSet;
use std::ffi::{c_char, c_void, CStr, CString};
use std::io::{Read, Write};
use std::mem::size_of;
use std::net::Shutdown;
use std::os::fd::AsRawFd;
use std::os::unix::ffi::OsStrExt;
use std::os::unix::net::{UnixListener, UnixStream};
use std::path::Path;
use std::sync::{Arc, Mutex};
use std::thread;
use std::time::Duration;

use vm_memory::ByteValued;

use super::super::fuse::{NotifyInvalEntryOut, NotifyInvalInodeOut, NotifyOpcode, OutHeader};
use super::super::worker::FsServer;
use super::passthrough::PassthroughFs;

const MUST_SCAN_SUB_DIRS: u32 = 0x1;
const USER_DROPPED: u32 = 0x2;
const KERNEL_DROPPED: u32 = 0x4;
const ITEM_CREATED: u32 = 0x100;
const ITEM_REMOVED: u32 = 0x200;
const ITEM_RENAMED: u32 = 0x800;

const CREATE_FLAG_NO_DEFER: u32 = 0x2;
const CREATE_FLAG_IGNORE_SELF: u32 = 0x8;
const CREATE_FLAG_FILE_EVENTS: u32 = 0x10;
const EVENT_ID_SINCE_NOW: u64 = u64::MAX;
const LATENCY_S: f64 = 0.02;
const WRITE_TIMEOUT: Duration = Duration::from_secs(1);
const CF_STRING_ENCODING_UTF8: u32 = 0x0800_0100;

type CfRef = *const c_void;
type Callback = extern "C" fn(CfRef, *mut c_void, usize, *mut c_void, *const u32, *const u64);

#[repr(C)]
struct StreamContext {
    version: isize,
    info: *mut c_void,
    retain: *const c_void,
    release: *const c_void,
    copy_description: *const c_void,
}

#[link(name = "CoreServices", kind = "framework")]
extern "C" {
    fn FSEventStreamCreate(
        allocator: CfRef,
        callback: Callback,
        context: *const StreamContext,
        paths: CfRef,
        since_when: u64,
        latency: f64,
        flags: u32,
    ) -> CfRef;
    fn FSEventStreamSetDispatchQueue(stream: CfRef, queue: *mut c_void);
    fn FSEventStreamStart(stream: CfRef) -> u8;
}

#[link(name = "CoreFoundation", kind = "framework")]
extern "C" {
    static kCFTypeArrayCallBacks: c_void;
    fn CFStringCreateWithCString(allocator: CfRef, s: *const c_char, encoding: u32) -> CfRef;
    fn CFArrayCreate(
        allocator: CfRef,
        values: *const CfRef,
        count: isize,
        cb: *const c_void,
    ) -> CfRef;
}

extern "C" {
    fn dispatch_queue_create(label: *const c_char, attr: *const c_void) -> *mut c_void;
}

struct Notifier {
    server: Arc<FsServer>,
    guest: Mutex<Option<UnixStream>>,
}

/// Watches `root` and serves notifications on the Unix socket `socket`.
pub fn start(server: Arc<FsServer>, root: &str, socket: &str) -> std::io::Result<()> {
    if let Some(fs) = server.passthrough() {
        fs.set_notified(false);
    }
    let root = CString::new(root).map_err(|_| std::io::ErrorKind::InvalidInput)?;
    let _ = std::fs::remove_file(socket);
    let listener = UnixListener::bind(socket)?;
    // shortcut: one notifier per device for the life of the process, never freed or stopped.
    let notifier: &'static Notifier = Box::leak(Box::new(Notifier {
        server,
        guest: Mutex::new(None),
    }));

    let context = StreamContext {
        version: 0,
        info: notifier as *const Notifier as *mut c_void,
        retain: std::ptr::null(),
        release: std::ptr::null(),
        copy_description: std::ptr::null(),
    };
    // SAFETY: plain CoreFoundation/FSEvents calls; the context is copied by FSEventStreamCreate
    // and `info` points to the leaked notifier, which lives for the rest of the process.
    unsafe {
        let path =
            CFStringCreateWithCString(std::ptr::null(), root.as_ptr(), CF_STRING_ENCODING_UTF8);
        let paths = CFArrayCreate(std::ptr::null(), &path, 1, &kCFTypeArrayCallBacks);
        let stream = FSEventStreamCreate(
            std::ptr::null(),
            on_events,
            &context,
            paths,
            EVENT_ID_SINCE_NOW,
            LATENCY_S,
            CREATE_FLAG_FILE_EVENTS | CREATE_FLAG_IGNORE_SELF | CREATE_FLAG_NO_DEFER,
        );
        if stream.is_null() {
            return Err(std::io::Error::other("FSEventStreamCreate failed"));
        }
        let queue = dispatch_queue_create(c"fs notify events".as_ptr(), std::ptr::null());
        FSEventStreamSetDispatchQueue(stream, queue);
        if FSEventStreamStart(stream) == 0 {
            return Err(std::io::Error::other("FSEventStreamStart failed"));
        }
    }

    // Agents only once events flow: a connected agent turns the long timeouts on.
    thread::Builder::new()
        .name("fs notify".into())
        .spawn(move || serve_agents(listener, |agent| notifier.connected(agent)))?;
    Ok(())
}

impl Notifier {
    fn connected(&self, agent: Option<UnixStream>) {
        let Some(fs) = self.server.passthrough() else {
            return;
        };
        let mut guest = self.guest.lock().unwrap();
        match agent {
            Some(agent) => {
                *guest = Some(agent);
                // Names and attributes cached before the agent (re)connected may have missed changes.
                if self.send(
                    fs,
                    &mut guest,
                    &invalidate_all(fs.epoch_survivors()).concat(),
                ) {
                    fs.set_notified(true);
                }
            }
            None => {
                fs.set_notified(false);
                *guest = None;
            }
        }
    }

    /// Writes to the agent; on failure drops it, with the long timeouts, and returns false. A write
    /// that times out may have sent part of a message, so the stream cannot be used again.
    fn send(&self, fs: &PassthroughFs, guest: &mut Option<UnixStream>, messages: &[u8]) -> bool {
        let Some(stream) = guest.as_mut() else {
            return false;
        };
        if stream.write_all(messages).is_ok() {
            return true;
        }
        fs.set_notified(false);
        let _ = stream.shutdown(Shutdown::Both);
        *guest = None;
        false
    }
}

/// Hands each agent that connects to `connected`, one at a time, and `None` once it is gone.
fn serve_agents(listener: UnixListener, connected: impl Fn(Option<UnixStream>)) {
    for stream in listener.incoming().flatten() {
        // A stuck agent must not hold the FSEvents queue and the guest lock for long.
        let no_sigpipe: libc::c_int = 1;
        // SAFETY: setsockopt only reads the int passed by pointer.
        unsafe {
            libc::setsockopt(
                stream.as_raw_fd(),
                libc::SOL_SOCKET,
                libc::SO_NOSIGPIPE,
                &no_sigpipe as *const _ as *const c_void,
                size_of::<libc::c_int>() as libc::socklen_t,
            )
        };
        let _ = stream.set_write_timeout(Some(WRITE_TIMEOUT));
        let Ok(writer) = stream.try_clone() else {
            continue;
        };
        connected(Some(writer));
        // The agent never writes, so a read only returns once it disconnects or the writer shut
        // the stream down.
        let mut byte = [0u8; 1];
        while matches!((&stream).read(&mut byte), Ok(n) if n > 0) {}
        connected(None);
    }
}

extern "C" fn on_events(
    _stream: CfRef,
    info: *mut c_void,
    count: usize,
    paths: *mut c_void,
    flags: *const u32,
    _ids: *const u64,
) {
    // SAFETY: `info` is the leaked notifier; without kFSEventStreamCreateFlagUseCFTypes, `paths`
    // is an array of `count` C strings and `flags` of `count` event flags.
    let (notifier, paths, flags) = unsafe {
        (
            &*(info as *const Notifier),
            std::slice::from_raw_parts(paths as *const *const c_char, count),
            std::slice::from_raw_parts(flags, count),
        )
    };
    let Some(fs) = notifier.server.passthrough() else {
        return;
    };

    let mut messages = Vec::new();
    let mut seen = HashSet::new();
    for (&path, &flags) in paths.iter().zip(flags) {
        // SAFETY: FSEvents passes NUL-terminated paths.
        let path = Path::new(std::ffi::OsStr::from_bytes(
            unsafe { CStr::from_ptr(path) }.to_bytes(),
        ));
        for message in changes(path, flags, |p| fs.known_inode(p), || fs.epoch_survivors()) {
            if seen.insert(message.clone()) {
                messages.extend_from_slice(&message);
            }
        }
    }
    if messages.is_empty() {
        return;
    }

    let mut guest = notifier.guest.lock().unwrap();
    notifier.send(fs, &mut guest, &messages);
}

/// The notifications one FSEvents event needs, for the inodes `known` maps host paths to and the
/// inodes INC_EPOCH does not reach (`survivors`).
fn changes<I: IntoIterator<Item = u64>>(
    path: &Path,
    flags: u32,
    known: impl Fn(&Path) -> Option<u64>,
    survivors: impl FnOnce() -> I,
) -> Vec<Vec<u8>> {
    if flags & (MUST_SCAN_SUB_DIRS | USER_DROPPED | KERNEL_DROPPED) != 0 {
        return invalidate_all(survivors());
    }

    let mut out = Vec::new();
    if flags & (ITEM_CREATED | ITEM_REMOVED | ITEM_RENAMED) != 0 {
        if let (Some(parent), Some(name)) = (path.parent(), path.file_name()) {
            if let Some(parent) = known(parent) {
                out.push(inval_entry(parent, name.as_bytes()));
                out.push(inval_inode(parent));
            }
        }
    }
    if let Some(inode) = known(path) {
        out.push(inval_inode(inode));
    }
    out
}

/// Drops everything the guest may have cached about the share. INC_EPOCH alone only drops names: an
/// open file is not looked up again, so its attributes and pages stay until they time out, and a
/// directory's cached listing stays too (the current directory is never looked up again). So the
/// `survivors`, open files and known directories, are invalidated one by one; every known inode
/// would flood the guest whenever a busy host overran FSEvents.
fn invalidate_all(survivors: impl IntoIterator<Item = u64>) -> Vec<Vec<u8>> {
    std::iter::once(inc_epoch())
        .chain(survivors.into_iter().map(inval_inode))
        .collect()
}

/// Makes the guest look up every cached name again (Linux 6.16).
fn inc_epoch() -> Vec<u8> {
    message(NotifyOpcode::IncEpoch, &[], &[])
}

fn inval_inode(inode: u64) -> Vec<u8> {
    let body = NotifyInvalInodeOut {
        ino: inode,
        off: 0,
        len: 0,
    };
    message(NotifyOpcode::InvalInode, body.as_slice(), &[])
}

fn inval_entry(parent: u64, name: &[u8]) -> Vec<u8> {
    let body = NotifyInvalEntryOut {
        parent,
        namelen: name.len() as u32,
        padding: 0,
    };
    let mut name = name.to_vec();
    name.push(0);
    message(NotifyOpcode::InvalEntry, body.as_slice(), &name)
}

fn message(opcode: NotifyOpcode, body: &[u8], tail: &[u8]) -> Vec<u8> {
    let header = OutHeader {
        len: (size_of::<OutHeader>() + body.len() + tail.len()) as u32,
        error: opcode as i32,
        unique: 0,
    };
    [header.as_slice(), body, tail].concat()
}

#[cfg(test)]
mod tests {
    use super::*;

    fn header(m: &[u8]) -> (u32, i32, u64) {
        let h = OutHeader::from_slice(&m[..size_of::<OutHeader>()]).unwrap();
        (h.len, h.error, h.unique)
    }

    #[test]
    fn messages_carry_their_length_and_code() {
        let m = inval_entry(7, b"name");
        assert_eq!(
            header(&m),
            (m.len() as u32, NotifyOpcode::InvalEntry as i32, 0)
        );
        assert_eq!(&m[m.len() - 5..], b"name\0");
        let m = inval_inode(9);
        assert_eq!(
            header(&m),
            (m.len() as u32, NotifyOpcode::InvalInode as i32, 0)
        );
    }

    #[test]
    fn a_new_name_invalidates_its_known_parent_only() {
        let known = |p: &Path| (p == Path::new("/r/dir")).then_some(5);
        let out = changes(Path::new("/r/dir/new"), ITEM_CREATED, known, Vec::new);
        assert_eq!(out, vec![inval_entry(5, b"new"), inval_inode(5)]);
    }

    #[test]
    fn a_modified_file_invalidates_itself() {
        let known = |p: &Path| (p == Path::new("/r/file")).then_some(3);
        let out = changes(Path::new("/r/file"), 0x1000, known, Vec::new);
        assert_eq!(out, vec![inval_inode(3)]);
        assert!(changes(Path::new("/r/other"), 0x1000, known, Vec::new).is_empty());
    }

    #[test]
    fn agents_are_reported_until_they_disconnect() {
        let socket = std::env::temp_dir().join(format!("krun-notify-{}.sock", std::process::id()));
        let _ = std::fs::remove_file(&socket);
        let listener = UnixListener::bind(&socket).unwrap();
        let (tx, rx) = std::sync::mpsc::channel();
        thread::spawn(move || serve_agents(listener, move |a| tx.send(a.is_some()).unwrap()));
        let timeout = std::time::Duration::from_secs(5);

        let agent = UnixStream::connect(&socket).unwrap();
        assert_eq!(rx.recv_timeout(timeout), Ok(true));
        drop(agent);
        assert_eq!(rx.recv_timeout(timeout), Ok(false));
        let _agent = UnixStream::connect(&socket).unwrap();
        assert_eq!(rx.recv_timeout(timeout), Ok(true));
        let _ = std::fs::remove_file(&socket);
    }

    fn server() -> Arc<FsServer> {
        let cfg = super::super::passthrough::Config {
            root_dir: std::env::temp_dir().to_str().unwrap().to_string(),
            attr_timeout: Duration::from_secs(60),
            entry_timeout: Duration::from_secs(60),
            ..Default::default()
        };
        super::super::super::worker::FsWorker::server(Some(cfg), false, Vec::new()).unwrap()
    }

    #[test]
    fn a_failed_write_drops_the_agent_and_the_long_timeouts() {
        let notifier = Notifier {
            server: server(),
            guest: Mutex::new(None),
        };
        let fs = notifier.server.passthrough().unwrap();
        let (agent, host) = UnixStream::pair().unwrap();
        notifier.connected(Some(agent));
        assert_eq!(fs.timeouts().0, Duration::from_secs(60));
        drop(host);
        let mut guest = notifier.guest.lock().unwrap();
        assert!(!notifier.send(fs, &mut guest, &inc_epoch()));
        assert!(guest.is_none());
        assert!(fs.timeouts().0 < Duration::from_secs(60));
    }

    #[test]
    fn a_failed_start_keeps_timeouts_capped() {
        let server = server();
        let fs = server.passthrough().unwrap();
        let capped = fs.timeouts();
        assert!(capped.0 < Duration::from_secs(60));
        fs.set_notified(true);
        assert!(start(server.clone(), "/", "/nonexistent-krun-dir/notify.sock").is_err());
        assert_eq!(fs.timeouts(), capped);
    }

    #[test]
    fn dropped_events_invalidate_everything_at_once() {
        let out = changes(Path::new("/r"), KERNEL_DROPPED, |_| Some(1), Vec::new);
        assert_eq!(out, vec![inc_epoch()]);
        assert_eq!(header(&out[0]), (16, NotifyOpcode::IncEpoch as i32, 0));
    }

    #[test]
    fn dropped_events_also_invalidate_open_files_only() {
        let out = changes(Path::new("/r"), USER_DROPPED, |_| Some(1), || [4, 9]);
        assert_eq!(out, vec![inc_epoch(), inval_inode(4), inval_inode(9)]);
        let (len, code, _) = header(&out[1]);
        assert_eq!(
            (len as usize, code),
            (out[1].len(), NotifyOpcode::InvalInode as i32)
        );
        let body = NotifyInvalInodeOut::from_slice(&out[1][size_of::<OutHeader>()..]).unwrap();
        assert_eq!((body.ino, body.off, body.len), (4, 0, 0));
    }
}
