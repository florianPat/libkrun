//! Tells the guest about changes made on the host, so it can cache attributes and entries for long.
//!
//! An FSEvents stream on the shared directory turns host changes into FUSE `INVAL_INODE` and
//! `INVAL_ENTRY` notifications for the inodes the guest knows. They go, as raw FUSE messages, to
//! whoever connects to a Unix socket: krunkit's vsock bridge forwards a guest agent's connection
//! there, and the agent hands each message to the guest's virtio-fs connection. Changes the guest
//! makes through this process are not reported back (`IgnoreSelf`).
//!
//! All devices share the socket. An agent connects once per mount and first sends the 36 byte tag of
//! the device it wants to hear about.
//!
//! After the invalidations of a change in a directory the guest knows comes a private message for
//! the guest module (`FSNOTIFY`), which raises the inotify event the change would have raised in
//! the guest, so file watchers in the guest see host edits. Lost events raise none.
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
const ITEM_INODE_META_MOD: u32 = 0x400;
const ITEM_RENAMED: u32 = 0x800;
const ITEM_MODIFIED: u32 = 0x1000;
const ITEM_CHANGE_OWNER: u32 = 0x4000;
const ITEM_IS_DIR: u32 = 0x20000;

// Not a FUSE code: the guest module handles it itself. Body: parent and child node ids (child 0
// for none), inotify mask, name length, then the name and a NUL.
const FSNOTIFY: i32 = 1000;
const IN_MODIFY: u32 = 0x2;
const IN_ATTRIB: u32 = 0x4;
const IN_CREATE: u32 = 0x100;
const IN_DELETE: u32 = 0x200;
const IN_ISDIR: u32 = 0x4000_0000;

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
    fn dispatch_queue_attr_make_with_qos_class(
        attr: *const c_void,
        qos_class: u32,
        relative_priority: i32,
    ) -> *const c_void;
}

pub type Tag = [u8; 36];

struct Notifier {
    server: Arc<FsServer>,
    guest: Mutex<Option<UnixStream>>,
    /// Held while an agent is served, so that a new one only takes over once the last is gone.
    serving: Mutex<()>,
}

static NOTIFIERS: Mutex<Vec<(Tag, &'static Notifier)>> = Mutex::new(Vec::new());

/// Watches `root` and serves notifications for the device `tag` on the Unix socket `socket`.
pub fn start(server: Arc<FsServer>, root: &str, tag: Tag, socket: &str) -> std::io::Result<()> {
    if let Some(fs) = server.passthrough() {
        fs.set_notified(false);
    }
    let root = CString::new(root).map_err(|_| std::io::ErrorKind::InvalidInput)?;
    listen(socket)?;
    // shortcut: one notifier per device for the life of the process, never freed or stopped.
    let notifier: &'static Notifier = Box::leak(Box::new(Notifier {
        server,
        guest: Mutex::new(None),
        serving: Mutex::new(()),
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
        // On a busy Mac a queue of default priority falls behind, and FSEvents drops events.
        let attr = dispatch_queue_attr_make_with_qos_class(
            std::ptr::null(),
            libc::qos_class_t::QOS_CLASS_USER_INTERACTIVE as u32,
            0,
        );
        let queue = dispatch_queue_create(c"fs notify events".as_ptr(), attr);
        FSEventStreamSetDispatchQueue(stream, queue);
        if FSEventStreamStart(stream) == 0 {
            return Err(std::io::Error::other("FSEventStreamStart failed"));
        }
    }

    // Agents only once events flow: a connected agent turns the long timeouts on.
    NOTIFIERS.lock().unwrap().push((tag, notifier));
    Ok(())
}

/// Binds the socket for the first device; later ones share it.
fn listen(socket: &str) -> std::io::Result<()> {
    static LISTENING: Mutex<bool> = Mutex::new(false);
    let mut listening = LISTENING.lock().unwrap();
    if !*listening {
        let _ = std::fs::remove_file(socket);
        let listener = UnixListener::bind(socket)?;
        thread::Builder::new()
            .name("fs notify".into())
            .spawn(move || accept_agents(listener, serve_tag))?;
        *listening = true;
    }
    Ok(())
}

fn serve_tag(tag: Tag, stream: UnixStream) {
    let notifier = NOTIFIERS
        .lock()
        .unwrap()
        .iter()
        .find(|(t, _)| *t == tag)
        .map(|(_, n)| *n);
    if let Some(notifier) = notifier {
        let _serving = notifier.serving.lock().unwrap();
        serve_agent(stream, |agent| notifier.connected(agent));
    }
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

/// Serves each agent that connects on its own thread, once it has sent its tag.
fn accept_agents(listener: UnixListener, serve: fn(Tag, UnixStream)) {
    for mut stream in listener.incoming().flatten() {
        let _ = thread::Builder::new()
            .name("fs notify agent".into())
            .spawn(move || {
                let mut tag = [0; 36];
                if stream.read_exact(&mut tag).is_ok() {
                    serve(tag, stream);
                }
            });
    }
}

/// Hands the agent to `connected`, and `None` once it is gone.
fn serve_agent(stream: UnixStream, connected: impl Fn(Option<UnixStream>)) {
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
        return;
    };
    connected(Some(writer));
    // After its tag the agent never writes, so a read only returns once it disconnects or the
    // writer shut the stream down.
    let mut byte = [0u8; 1];
    while matches!((&stream).read(&mut byte), Ok(n) if n > 0) {}
    connected(None);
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

    fs.note_host_events();
    let mut messages = Vec::new();
    let mut seen = HashSet::new();
    for (&path, &flags) in paths.iter().zip(flags) {
        // SAFETY: FSEvents passes NUL-terminated paths.
        let path = Path::new(std::ffi::OsStr::from_bytes(
            unsafe { CStr::from_ptr(path) }.to_bytes(),
        ));
        for message in changes(path, flags, |p| fs.host_inode(p), || fs.epoch_survivors()) {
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

/// The notifications one FSEvents event needs, for what `host` finds at a path (see
/// `PassthroughFs::host_inode`) and the inodes INC_EPOCH does not reach (`survivors`).
fn changes<I: IntoIterator<Item = (u64, bool)>>(
    path: &Path,
    flags: u32,
    host: impl Fn(&Path) -> Option<Option<u64>>,
    survivors: impl FnOnce() -> I,
) -> Vec<Vec<u8>> {
    if flags & (MUST_SCAN_SUB_DIRS | USER_DROPPED | KERNEL_DROPPED) != 0 {
        return invalidate_all(survivors());
    }

    let mut out = Vec::new();
    let parent = path
        .parent()
        .zip(path.file_name())
        .and_then(|(parent, name)| Some((host(parent)??, name.as_bytes())));
    let this = host(path);
    if let Some((parent, name)) = parent {
        if flags & (ITEM_CREATED | ITEM_REMOVED | ITEM_RENAMED) != 0 {
            out.push(inval_entry(parent, name));
            out.push(inval_inode(parent));
        }
    }
    if let Some(Some(inode)) = this {
        out.push(inval_inode(inode));
    }
    if let Some((parent, name)) = parent {
        let mask = watch_mask(flags, this);
        if mask != 0 {
            out.push(fsnotify(parent, this.flatten().unwrap_or(0), mask, name));
        }
    }
    out
}

/// The inotify events for a change with these FSEvents `flags`, which accumulate over a latency
/// window (a new file that was then written reports Created|Modified), so what is at the path now
/// decides: a name that is gone was deleted, a renamed one that is there, or a new one whose inode
/// the guest does not know, was created, anything else was modified. A created file with content,
/// or one renamed over a name (an atomic save), is also modified, as a local write would report
/// it; watchers that already track the name only react to that.
fn watch_mask(flags: u32, this: Option<Option<u64>>) -> u32 {
    let file = flags & ITEM_IS_DIR == 0;
    let mask = match this {
        None => IN_DELETE,
        Some(known)
            if flags & ITEM_RENAMED != 0 || (known.is_none() && flags & ITEM_CREATED != 0) =>
        {
            if file && flags & (ITEM_MODIFIED | ITEM_RENAMED) != 0 {
                IN_CREATE | IN_MODIFY
            } else {
                IN_CREATE
            }
        }
        Some(_) if flags & ITEM_MODIFIED != 0 => IN_MODIFY,
        Some(_) if flags & (ITEM_INODE_META_MOD | ITEM_CHANGE_OWNER) != 0 => IN_ATTRIB,
        Some(_) if flags & (ITEM_CREATED | ITEM_REMOVED) != 0 => IN_MODIFY,
        Some(_) => return 0,
    };
    if file {
        mask
    } else {
        mask | IN_ISDIR
    }
}

/// Drops everything the guest may have cached about the share. INC_EPOCH alone only drops names: an
/// open file is not looked up again, so its attributes and pages stay until they time out, and a
/// directory's cached listing stays too (the current directory is never looked up again). So the
/// `survivors`, open files and known directories, are invalidated one by one; every known inode
/// would flood the guest whenever a busy host overran FSEvents.
///
/// A directory gets one byte invalidated: Linux drops a listing that misses a page, and krunfs
/// keeps it if the directory's times are still the same.
fn invalidate_all(survivors: impl IntoIterator<Item = (u64, bool)>) -> Vec<Vec<u8>> {
    std::iter::once(inc_epoch())
        .chain(
            survivors
                .into_iter()
                .map(|(inode, is_dir)| inval_range(inode, i64::from(is_dir))),
        )
        .collect()
}

/// Makes the guest look up every cached name again (Linux 6.16).
fn inc_epoch() -> Vec<u8> {
    message(NotifyOpcode::IncEpoch, &[], &[])
}

fn inval_inode(inode: u64) -> Vec<u8> {
    inval_range(inode, 0)
}

/// `len` 0 is the whole file.
fn inval_range(inode: u64, len: i64) -> Vec<u8> {
    let body = NotifyInvalInodeOut {
        ino: inode,
        off: 0,
        len,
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

fn fsnotify(parent: u64, child: u64, mask: u32, name: &[u8]) -> Vec<u8> {
    let body = [
        &parent.to_le_bytes()[..],
        &child.to_le_bytes(),
        &mask.to_le_bytes(),
        &(name.len() as u32).to_le_bytes(),
    ]
    .concat();
    message_code(FSNOTIFY, &body, &[name, b"\0"].concat())
}

fn message(opcode: NotifyOpcode, body: &[u8], tail: &[u8]) -> Vec<u8> {
    message_code(opcode as i32, body, tail)
}

fn message_code(code: i32, body: &[u8], tail: &[u8]) -> Vec<u8> {
    let header = OutHeader {
        len: (size_of::<OutHeader>() + body.len() + tail.len()) as u32,
        error: code,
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

    // A host with the directory /r/dir (known as 5), the file /r/dir/file (known as 3), and the
    // given other paths, which the guest does not know.
    fn host<'a>(others: &'a [&str]) -> impl Fn(&Path) -> Option<Option<u64>> + 'a {
        move |p: &Path| match p.to_str().unwrap() {
            "/r/dir" => Some(Some(5)),
            "/r/dir/file" => Some(Some(3)),
            p if others.contains(&p) => Some(None),
            _ => None,
        }
    }

    #[test]
    fn a_new_name_invalidates_its_known_parent_and_raises_create() {
        let out = changes(
            Path::new("/r/dir/new"),
            ITEM_CREATED | ITEM_MODIFIED,
            host(&["/r/dir/new"]),
            Vec::new,
        );
        let want = [
            inval_entry(5, b"new"),
            inval_inode(5),
            fsnotify(5, 0, IN_CREATE | IN_MODIFY, b"new"),
        ];
        assert_eq!(out, want);
        let out = changes(Path::new("/r/x/new"), ITEM_CREATED, host(&[]), Vec::new);
        assert!(out.is_empty());
    }

    #[test]
    fn a_modified_file_invalidates_itself_and_raises_modify() {
        let out = changes(Path::new("/r/dir/file"), ITEM_MODIFIED, host(&[]), Vec::new);
        assert_eq!(
            out,
            vec![inval_inode(3), fsnotify(5, 3, IN_MODIFY, b"file")]
        );
    }

    #[test]
    fn watch_masks_follow_what_is_at_the_path_now() {
        let all = ITEM_CREATED | ITEM_REMOVED | ITEM_MODIFIED;
        assert_eq!(watch_mask(all, None), IN_DELETE);
        assert_eq!(watch_mask(all, Some(None)), IN_CREATE | IN_MODIFY);
        assert_eq!(watch_mask(ITEM_CREATED, Some(None)), IN_CREATE);
        assert_eq!(watch_mask(all, Some(Some(3))), IN_MODIFY);
        assert_eq!(watch_mask(ITEM_RENAMED, Some(None)), IN_CREATE | IN_MODIFY);
        assert_eq!(
            watch_mask(ITEM_RENAMED, Some(Some(3))),
            IN_CREATE | IN_MODIFY
        );
        assert_eq!(watch_mask(ITEM_MODIFIED, Some(None)), IN_MODIFY);
        assert_eq!(watch_mask(ITEM_INODE_META_MOD, Some(Some(3))), IN_ATTRIB);
        let dir = ITEM_CREATED | ITEM_IS_DIR;
        assert_eq!(watch_mask(dir, Some(None)), IN_CREATE | IN_ISDIR);
        assert_eq!(watch_mask(0x8000, Some(Some(3))), 0);
    }

    #[test]
    fn fsnotify_messages_carry_ids_mask_and_name() {
        let m = fsnotify(5, 3, IN_MODIFY, b"file");
        assert_eq!(header(&m), (m.len() as u32, FSNOTIFY, 0));
        assert_eq!(m.len(), 16 + 24 + 5);
        let body = &m[16..];
        assert_eq!(u64::from_le_bytes(body[..8].try_into().unwrap()), 5);
        assert_eq!(u64::from_le_bytes(body[8..16].try_into().unwrap()), 3);
        assert_eq!(
            u32::from_le_bytes(body[16..20].try_into().unwrap()),
            IN_MODIFY
        );
        assert_eq!(u32::from_le_bytes(body[20..24].try_into().unwrap()), 4);
        assert_eq!(&body[24..], b"file\0");
    }

    #[test]
    fn an_agent_is_reported_until_it_disconnects() {
        let (agent, host) = UnixStream::pair().unwrap();
        let (tx, rx) = std::sync::mpsc::channel();
        thread::spawn(move || serve_agent(host, move |a| tx.send(a.is_some()).unwrap()));
        let timeout = Duration::from_secs(5);
        assert_eq!(rx.recv_timeout(timeout), Ok(true));
        drop(agent);
        assert_eq!(rx.recv_timeout(timeout), Ok(false));
    }

    #[test]
    fn each_agent_hears_about_the_device_it_names() {
        let socket = std::env::temp_dir().join(format!("krun-notify-{}.sock", std::process::id()));
        let socket = socket.to_str().unwrap();
        let root = std::env::temp_dir();
        let root = root.to_str().unwrap();
        let (a, b) = (server(), server());
        start(a.clone(), root, [b'a'; 36], socket).unwrap();
        start(b.clone(), root, [b'b'; 36], socket).unwrap();
        let long =
            |s: &Arc<FsServer>| s.passthrough().unwrap().timeouts().0 == Duration::from_secs(60);
        let wait = |done: &dyn Fn() -> bool| {
            (0..500).any(|_| {
                thread::sleep(Duration::from_millis(10));
                done()
            })
        };

        // An agent that never names a device must not keep the others waiting.
        let _silent = UnixStream::connect(socket).unwrap();
        let mut agent_b = UnixStream::connect(socket).unwrap();
        agent_b.write_all(&[b'b'; 36]).unwrap();
        assert!(wait(&|| long(&b)));
        assert!(!long(&a));
        let mut agent_a = UnixStream::connect(socket).unwrap();
        agent_a.write_all(&[b'a'; 36]).unwrap();
        assert!(wait(&|| long(&a)));
        drop(agent_b);
        assert!(wait(&|| !long(&b)));
        assert!(long(&a));
        let _ = std::fs::remove_file(socket);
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
            serving: Mutex::new(()),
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
        assert!(start(server.clone(), "/\0", [0; 36], "/unused").is_err());
        assert_eq!(fs.timeouts(), capped);
    }

    #[test]
    fn dropped_events_invalidate_everything_at_once() {
        let out = changes(Path::new("/r"), KERNEL_DROPPED, |_| Some(Some(1)), Vec::new);
        assert_eq!(out, vec![inc_epoch()]);
        assert_eq!(header(&out[0]), (16, NotifyOpcode::IncEpoch as i32, 0));
    }

    #[test]
    fn dropped_events_also_invalidate_open_files_and_directories() {
        let survivors = || [(4, false), (9, true)];
        let out = changes(Path::new("/r"), USER_DROPPED, |_| Some(Some(1)), survivors);
        assert_eq!(out, vec![inc_epoch(), inval_inode(4), inval_range(9, 1)]);
        let (len, code, _) = header(&out[1]);
        assert_eq!(
            (len as usize, code),
            (out[1].len(), NotifyOpcode::InvalInode as i32)
        );
        let body = NotifyInvalInodeOut::from_slice(&out[1][size_of::<OutHeader>()..]).unwrap();
        assert_eq!((body.ino, body.off, body.len), (4, 0, 0));
    }
}
