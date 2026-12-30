// Copyright 2019 The Chromium OS Authors. All rights reserved.
// Use of this source code is governed by a BSD-style license that can be
// found in the LICENSE file.

use std::collections::btree_map;
use std::collections::BTreeMap;
use std::collections::HashMap;
use std::collections::VecDeque;
use std::ffi::{CStr, CString};
use std::fs::File;
use std::hash::{DefaultHasher, Hash, Hasher};
use std::io;
use std::mem::MaybeUninit;
use std::os::unix::fs::MetadataExt;
use std::os::unix::io::{AsRawFd, FromRawFd, RawFd};
use std::os::unix::net::UnixListener;
use std::path::Path;
use std::ptr::null_mut;
use std::str::FromStr;
use std::sync::atomic::{AtomicBool, AtomicI64, AtomicU64, Ordering};
use std::sync::{Arc, Mutex, RwLock, Weak};
use std::time::Duration;

use crossbeam_channel::{unbounded, Sender};
use nix::errno::Errno;
use utils::worker_message::WorkerMessage;

use crate::virtio::fs::filesystem::SecContext;

use super::super::super::linux_errno::{enosys, estale, linux_error, LINUX_ERANGE};
use super::super::bindings;
use super::super::filesystem::{
    Context, DirEntry, Entry, ExportTable, Extensions, FileSystem, FsOptions, GetxattrReply,
    ListxattrReply, OpenOptions, SetattrValid, ZeroCopyReader, ZeroCopyWriter,
};
use super::super::fuse;
use super::super::inode_alloc::InodeAllocator;
use super::super::multikey::MultikeyBTreeMap;

const XATTR_KEY: &[u8] = b"user.containers.override_stat\0";
const SECURITY_CAPABILITY: &[u8] = b"security.capability\0";

const MACOS_XATTR_PREFIX: &[u8] = b"com.apple.";

const UID_MAX: u32 = u32::MAX - 1;

type Inode = u64;
type Handle = u64;

#[derive(Clone, Copy, PartialOrd, Ord, PartialEq, Eq)]
struct InodeAltKey {
    ino: u64,
    dev: i32,
}

struct InodeData {
    inode: Inode,
    ino: u64,
    dev: i32,
    refcount: AtomicU64,
    unlinked_fd: AtomicI64,
    is_dir: bool,
    // Each guest process that maps a file keeps its own handle open, so the read-only handles of
    // an inode share one host file instead of holding one descriptor each.
    read_only_file: Mutex<Weak<RwLock<File>>>,
}

impl Drop for InodeData {
    fn drop(&mut self) {
        let fd = *self.unlinked_fd.get_mut();
        if fd >= 0 {
            unsafe { libc::close(fd as RawFd) };
        }
    }
}

enum InodeHandle {
    Fd(RawFd),
    Path(CString),
}

struct CachedDirEntry {
    ino: bindings::ino64_t,
    name: Box<[u8]>,
    type_: u8,
}

// A listing that readers without a handle are part way through; `id` is in the offsets they got.
struct Listing {
    inode: Inode,
    id: u64,
    readers: usize,
    stream: Arc<DirStream>,
}

// What getattrlistbulk() returns for one entry, in the order of the attribute bits.
#[repr(C, packed(4))]
#[derive(Clone, Copy)]
struct BulkEntry {
    len: u32,
    returned: libc::attribute_set_t,
    name: libc::attrreference_t,
    dev: i32,
    obj_type: u32,
    birthtime: libc::timespec,
    mtime: libc::timespec,
    ctime: libc::timespec,
    atime: libc::timespec,
    uid: u32,
    gid: u32,
    mode: u32,
    flags: u32,
    ino: u64,
    nlink: u32,
    alloc_size: i64,
    block_size: u32,
    size: i64,
}

// The same for the entries that only need a name.
#[repr(C, packed(4))]
#[derive(Clone, Copy)]
struct BulkName {
    len: u32,
    returned: libc::attribute_set_t,
    name: libc::attrreference_t,
    obj_type: u32,
    ino: u64,
}

const BULK_NAME_ATTRS: u32 = libc::ATTR_CMN_RETURNED_ATTRS
    | libc::ATTR_CMN_NAME
    | libc::ATTR_CMN_OBJTYPE
    | libc::ATTR_CMN_FILEID;
const BULK_ATTRS: u32 = BULK_NAME_ATTRS
    | libc::ATTR_CMN_DEVID
    | libc::ATTR_CMN_CRTIME
    | libc::ATTR_CMN_MODTIME
    | libc::ATTR_CMN_CHGTIME
    | libc::ATTR_CMN_ACCTIME
    | libc::ATTR_CMN_OWNERID
    | libc::ATTR_CMN_GRPID
    | libc::ATTR_CMN_ACCESSMASK
    | libc::ATTR_CMN_FLAGS;
const BULK_FILE_ATTRS: u32 = libc::ATTR_FILE_LINKCOUNT
    | libc::ATTR_FILE_ALLOCSIZE
    | libc::ATTR_FILE_IOBLOCKSIZE
    | libc::ATTR_FILE_DATALENGTH;
// About as many entries as fit into the guest's READDIRPLUS of 32 KiB.
const BULK_BUFFER: usize = 32768;

impl BulkEntry {
    // None for what must be asked by name: a directory may be a mount point, whose attributes here
    // are those of the directory below it.
    fn attributes(&self) -> Option<bindings::stat64> {
        let kind = self.mode as u16 & libc::S_IFMT;
        if self.returned.fileattr != BULK_FILE_ATTRS
            || (kind != libc::S_IFREG && kind != libc::S_IFLNK)
        {
            return None;
        }
        let mut st: bindings::stat64 = unsafe { std::mem::zeroed() };
        st.st_dev = self.dev;
        st.st_mode = self.mode as u16;
        st.st_nlink = self.nlink as u16;
        st.st_ino = self.ino;
        st.st_uid = self.uid;
        st.st_gid = self.gid;
        (st.st_atime, st.st_atime_nsec) = (self.atime.tv_sec, self.atime.tv_nsec);
        (st.st_mtime, st.st_mtime_nsec) = (self.mtime.tv_sec, self.mtime.tv_nsec);
        (st.st_ctime, st.st_ctime_nsec) = (self.ctime.tv_sec, self.ctime.tv_nsec);
        (st.st_birthtime, st.st_birthtime_nsec) = (self.birthtime.tv_sec, self.birthtime.tv_nsec);
        st.st_size = self.size;
        st.st_blocks = self.alloc_size / 512;
        st.st_blksize = self.block_size as i32;
        st.st_flags = self.flags;
        Some(st)
    }
}

// `enum vtype` of <sys/vnode.h>
fn dirent_type(vtype: u32) -> u8 {
    match vtype {
        1 => libc::DT_REG,
        2 => libc::DT_DIR,
        3 => libc::DT_BLK,
        4 => libc::DT_CHR,
        5 => libc::DT_LNK,
        6 => libc::DT_SOCK,
        7 => libc::DT_FIFO,
        _ => libc::DT_UNKNOWN,
    }
}

// exFAT's getattrlistbulk() reports other inode numbers and times than its stat().
fn is_apfs(fd: RawFd) -> bool {
    let mut fs = MaybeUninit::<libc::statfs>::zeroed();
    // SAFETY: the kernel only writes into `fs`, which is valid when zeroed.
    unsafe {
        libc::fstatfs(fd, fs.as_mut_ptr()) == 0
            && CStr::from_ptr(fs.assume_init_ref().f_fstypename.as_ptr()) == c"apfs"
    }
}

struct DirStream {
    entries: Vec<CachedDirEntry>,
    ready: bool,
}

impl DirStream {
    fn new() -> Self {
        Self {
            entries: Vec::new(),
            ready: false,
        }
    }

    fn get_entry<'a>(&'a self, offset: u64) -> Option<DirEntry<'a>> {
        self.entries.get(offset as usize).map(|e| DirEntry {
            ino: e.ino,
            // offset points to the next entry, not the current one
            offset: offset + 1,
            type_: u32::from(e.type_),
            name: &e.name,
        })
    }

    fn content_id(&self) -> u64 {
        let mut hasher = DefaultHasher::new();
        for e in &self.entries {
            (e.ino, &e.name, e.type_).hash(&mut hasher);
        }
        match hasher.finish() & LISTING_ID_MASK {
            LISTING_END => LISTING_END + 1,
            id => id,
        }
    }

    // The listing, with the attributes of the files among its first entries. An error leaves the
    // listing empty and `fd` at the start of the directory.
    fn fill_with_attributes(&mut self, fd: RawFd) -> io::Result<Vec<Option<bindings::stat64>>> {
        let result = self.read_bulk(fd);
        if result.is_err() {
            self.entries.clear();
            unsafe { libc::lseek(fd, 0, libc::SEEK_SET) };
        }
        result
    }

    fn read_bulk(&mut self, fd: RawFd) -> io::Result<Vec<Option<bindings::stat64>>> {
        let attributes = self.read_entries(fd, true)?;
        let first = self.entries.len();
        while !self.read_entries(fd, false)?.is_empty() {}
        if self.entries.len() == first {
            return Ok(attributes);
        }
        // The names of a large directory take longer than an event about a changed file, so its
        // attributes are read again at the end.
        unsafe { libc::lseek(fd, 0, libc::SEEK_SET) };
        let mut start = DirStream::new();
        let attributes = start.read_entries(fd, true)?;
        Ok(attributes
            .into_iter()
            .zip(start.entries.iter().zip(&self.entries))
            .map(|(st, (now, listed))| st.filter(|_| now.name == listed.name))
            .collect())
    }

    // Adds what one call returns, nothing at the end. The result has an item for each new entry.
    fn read_entries(
        &mut self,
        fd: RawFd,
        first: bool,
    ) -> io::Result<Vec<Option<bindings::stat64>>> {
        let mut attributes = Vec::new();
        // An entry without file attributes is shorter than the `BulkEntry` that is read from it.
        let mut buf = vec![0u8; BULK_BUFFER + size_of::<BulkEntry>()];
        let mut wanted = libc::attrlist {
            bitmapcount: libc::ATTR_BIT_MAP_COUNT,
            reserved: 0,
            commonattr: if first { BULK_ATTRS } else { BULK_NAME_ATTRS },
            volattr: 0,
            dirattr: 0,
            fileattr: if first { BULK_FILE_ATTRS } else { 0 },
            forkattr: 0,
        };
        // SAFETY: the kernel writes at most `BULK_BUFFER` bytes into `buf`.
        let count = unsafe {
            libc::getattrlistbulk(
                fd,
                (&raw mut wanted).cast(),
                buf.as_mut_ptr().cast(),
                BULK_BUFFER,
                0,
            )
        };
        if count < 0 {
            return Err(linux_error(io::Error::last_os_error()));
        }
        let mut entry = buf.as_ptr();
        for _ in 0..count {
            // SAFETY: the kernel filled in `count` entries, each `len` bytes long with its name
            // inside.
            unsafe {
                let head = entry.cast::<BulkName>().read_unaligned();
                // Without one of these the fields after it are elsewhere.
                if head.returned.commonattr != wanted.commonattr {
                    return Err(einval());
                }
                let (ino, obj_type) = if first {
                    let full = entry.cast::<BulkEntry>().read_unaligned();
                    attributes.push(full.attributes());
                    (full.ino, full.obj_type)
                } else {
                    attributes.push(None);
                    (head.ino, head.obj_type)
                };
                let name = entry
                    .add(std::mem::offset_of!(BulkName, name))
                    .offset(head.name.attr_dataoffset as isize);
                // The length counts the NUL.
                let name = std::slice::from_raw_parts(name, head.name.attr_length as usize - 1);
                self.entries.push(CachedDirEntry {
                    ino,
                    name: name.into(),
                    type_: dirent_type(obj_type),
                });
                entry = entry.add(head.len as usize);
            }
        }
        Ok(attributes)
    }

    fn fill_from_fd(&mut self, fd: RawFd) -> io::Result<()> {
        // fdopendir() takes ownership of the fd, so we need to obtain a new one
        // to be donated.
        let newfd = unsafe { libc::dup(fd) };
        if newfd < 0 {
            return Err(linux_error(io::Error::last_os_error()));
        }
        let dir = unsafe { libc::fdopendir(newfd) };
        if dir.is_null() {
            let err = io::Error::last_os_error();
            let _ = unsafe { libc::close(newfd) };
            return Err(linux_error(err));
        }

        loop {
            // To detect if error happened in readdir we should clear errno
            // before the call and then verify it after
            Errno::clear();
            let dentry = unsafe { libc::readdir(dir) };
            if dentry.is_null() {
                let errno = Errno::last_raw();
                if errno != 0 {
                    let err = io::Error::from_raw_os_error(errno);
                    let _ = unsafe { libc::closedir(dir) };
                    // Error happened in readdir, but we keep the entries we
                    // already read to handle the partial read.
                    return Err(linux_error(err));
                }
                break;
            }
            // SAFETY: dentry is not null.
            // We trust macOS to return correct number of bytes for the name
            // length. The lifetime of a slice does not escape the unsafe block
            // as we copy the data into box right away.
            let name = unsafe {
                let name_len = usize::from((*dentry).d_namlen);
                let name_ptr = (*dentry).d_name.as_ptr().cast();
                let name = std::slice::from_raw_parts(name_ptr, name_len);

                if name == b"." || name == b".." {
                    continue;
                }
                Box::<[u8]>::from(name)
            };

            // SAFETY: dentry is not null.
            let ino = unsafe { (*dentry).d_ino };
            // SAFETY: dentry is not null. The entry types use the same
            // exact constants (`libc::DT_*`) on macOS, Linux, and FUSE.
            let type_ = unsafe { (*dentry).d_type };

            self.entries.push(CachedDirEntry { ino, name, type_ });
        }

        unsafe { libc::closedir(dir) };
        Ok(())
    }
}

// Handle-less listings: the listing id above, the entry index below this bit of an offset. Offsets
// stay positive, as the guest keeps them in a loff_t.
const LISTING_SHIFT: u32 = 32;
const LISTING_INDEX_MASK: u64 = (1 << LISTING_SHIFT) - 1;
const LISTING_ID_MASK: u64 = (1 << 31) - 1;
// In place of the listing id after the last entry: krunfs then does not ask for more. ("KRUN")
const LISTING_END: u64 = 0x4b52_554e;
const GUEST_PAGE: u32 = 4096;
// Readers that stop early leave their listing behind; beyond this many the oldest goes.
const MAX_LISTINGS: usize = 256;

// Opening a file on macOS costs more than ten times a dup(), so read-only opens reuse an fd kept
// per inode until the guest forgets the inode or the cache is full. A full scan of a source tree
// (grep, an IDE indexer) cycles through tens of thousands of files.
const RO_FD_CACHE_MAX: usize = 32768;

struct RoFdCache {
    fds: HashMap<Inode, File>,
    // Also holds inodes that have left `fds`.
    inodes: Vec<Inode>,
    capacity: usize,
}

impl RoFdCache {
    fn new(capacity: usize) -> Self {
        Self {
            fds: HashMap::new(),
            inodes: Vec::new(),
            capacity,
        }
    }

    fn insert(&mut self, inode: Inode, file: File) {
        if self.capacity == 0 || self.fds.contains_key(&inode) {
            return;
        }
        // A random one: the oldest would be the next one needed when a tree with more files than
        // fit is read again and again, so nothing would ever be found.
        while self.fds.len() >= self.capacity && !self.inodes.is_empty() {
            let old = self
                .inodes
                .swap_remove(rand::random_range(0..self.inodes.len()));
            self.fds.remove(&old);
        }
        if self.inodes.len() >= 2 * self.capacity {
            let fds = &self.fds;
            self.inodes.retain(|i| fds.contains_key(i));
        }
        self.fds.insert(inode, file);
        self.inodes.push(inode);
    }
}

/// How many directories the guest changed last stay open, to skip the walk of their volfs path.
const DIR_FD_CACHE: usize = 64;

/// Where to find a directory entry: a name relative to an open directory, or a whole path.
struct HostEntry {
    dir: Option<Arc<File>>,
    path: CString,
}

impl HostEntry {
    fn dirfd(&self) -> RawFd {
        self.dir.as_ref().map_or(libc::AT_FDCWD, |d| d.as_raw_fd())
    }
}

struct HandleData {
    inode: Inode,
    file: Arc<RwLock<File>>,
    dirstream: Mutex<DirStream>,
}

fn ebadf() -> io::Error {
    linux_error(io::Error::from_raw_os_error(libc::EBADF))
}

fn einval() -> io::Error {
    linux_error(io::Error::from_raw_os_error(libc::EINVAL))
}

fn item_to_value(item: &[u8], radix: u32) -> Option<u32> {
    match std::str::from_utf8(item) {
        Ok(val) => match u32::from_str_radix(val, radix) {
            Ok(i) => Some(i),
            Err(e) => {
                debug!("invalid value: {radix} err={e}");
                None
            }
        },
        Err(_) => None,
    }
}

fn get_xattr_common(buf: &[u8]) -> io::Result<(Option<u32>, Option<u32>, Option<u32>)> {
    let mut items = buf.split(|c| *c == b':');

    let uid = match items.next() {
        Some(item) => item_to_value(item, 10),
        None => None,
    };
    let gid = match items.next() {
        Some(item) => item_to_value(item, 10),
        None => None,
    };
    let mode = match items.next() {
        Some(item) => item_to_value(item, 8),
        None => None,
    };

    Ok((uid, gid, mode))
}

/// Whether the names `list` returns include `XATTR_KEY`. On APFS, asking for a name a file
/// doesn't have takes several times longer than listing its names, and most files have no
/// override, so the owner lookups list the names first. If the list fails or doesn't fit, it
/// answers yes and the caller asks for the value directly.
fn has_override_xattr(list: impl FnOnce(*mut libc::c_char, usize) -> isize) -> bool {
    let mut names = [0u8; 1024];
    let res = list(names.as_mut_ptr().cast(), names.len());
    if res < 0 {
        return true;
    }
    let key = &XATTR_KEY[..XATTR_KEY.len() - 1];
    names[..res as usize]
        .split(|c| *c == 0)
        .any(|name| name == key)
}

fn get_xattr_fstat(
    fd: RawFd,
    st: bindings::stat64,
) -> io::Result<(Option<u32>, Option<u32>, Option<u32>)> {
    let mut buf: Vec<u8> = vec![0; 32];
    let options = if (st.st_mode & libc::S_IFMT) == libc::S_IFLNK {
        libc::XATTR_NOFOLLOW
    } else {
        0
    };
    if !has_override_xattr(|names, len| unsafe { libc::flistxattr(fd, names, len, options) }) {
        return Ok((None, None, None));
    }
    let res = unsafe {
        libc::fgetxattr(
            fd,
            XATTR_KEY.as_ptr() as *const i8,
            buf.as_mut_ptr() as *mut libc::c_void,
            buf.len(),
            0,
            options,
        )
    };
    if res < 0 {
        debug!("fget_xattr error: {res}");
        return Ok((None, None, None));
    }

    buf.resize(res as usize, 0);

    get_xattr_common(&buf)
}

fn get_xattr_lstat(
    path: &CString,
    st: bindings::stat64,
) -> io::Result<(Option<u32>, Option<u32>, Option<u32>)> {
    let mut buf: Vec<u8> = vec![0; 32];
    let options = if (st.st_mode & libc::S_IFMT) == libc::S_IFLNK {
        libc::XATTR_NOFOLLOW
    } else {
        0
    };
    if !has_override_xattr(|names, len| unsafe {
        libc::listxattr(path.as_ptr(), names, len, options)
    }) {
        return Ok((None, None, None));
    }
    let res = unsafe {
        libc::getxattr(
            path.as_ptr(),
            XATTR_KEY.as_ptr() as *const i8,
            buf.as_mut_ptr() as *mut libc::c_void,
            buf.len(),
            0,
            options,
        )
    };
    if res < 0 {
        debug!("fget_xattr error: {res}");
        return Ok((None, None, None));
    }

    buf.resize(res as usize, 0);

    get_xattr_common(&buf)
}

fn is_valid_owner(owner: Option<(u32, u32)>) -> bool {
    if let Some(owner) = owner {
        if owner.0 < UID_MAX && owner.1 < UID_MAX {
            return true;
        }
    }

    false
}

// We won't need this once expressions like "if let ... &&" are allowed.
#[allow(clippy::unnecessary_unwrap)]
fn set_xattr_stat(
    ctx: &Context,
    file: &InodeHandle,
    st: Option<bindings::stat64>,
    owner: Option<(u32, u32)>,
    mode: Option<u32>,
) -> io::Result<()> {
    let st = st.unwrap_or(istat(ctx, PermissionSemantics::LinuxComplete, file, true)?);
    let options = if (st.st_mode & libc::S_IFMT) == libc::S_IFLNK {
        libc::XATTR_NOFOLLOW
    } else {
        0
    };

    let buf = if is_valid_owner(owner) && mode.is_some() {
        let owner = owner.unwrap();
        let mode = mode.unwrap();
        format!("{}:{}:0{:o}", owner.0, owner.1, mode)
    } else {
        let (orig_uid, orig_gid, orig_mode) = match file {
            InodeHandle::Fd(fd) => get_xattr_fstat(*fd, st)?,
            InodeHandle::Path(ref c_path) => get_xattr_lstat(c_path, st)?,
        };

        let (uid, gid) = match owner {
            Some(o) => {
                let uid = if o.0 < UID_MAX { Some(o.0) } else { orig_uid };
                let gid = if o.1 < UID_MAX { Some(o.1) } else { orig_gid };
                (uid, gid)
            }
            None => (orig_uid, orig_gid),
        };

        let mut buf = String::new();
        if let Some(uid) = uid {
            buf.push_str(&format!("{uid}"));
        } else {
            buf.push('x');
        }
        if let Some(gid) = gid {
            buf.push_str(&format!(":{gid}:"));
        } else {
            buf.push_str(":x:");
        }
        if let Some(mode) = mode {
            buf.push_str(&format!("0{:o}", mode));
        } else if let Some(orig_mode) = orig_mode {
            buf.push_str(&format!("0{:o}", orig_mode));
        } else {
            buf.push('x');
        }
        buf
    };

    let res = match file {
        InodeHandle::Path(path) => unsafe {
            libc::setxattr(
                path.as_ptr(),
                XATTR_KEY.as_ptr() as *const i8,
                buf.as_ptr() as *mut libc::c_void,
                buf.len() as libc::size_t,
                0,
                options,
            )
        },
        InodeHandle::Fd(fd) => unsafe {
            libc::fsetxattr(
                *fd,
                XATTR_KEY.as_ptr() as *const i8,
                buf.as_ptr() as *mut libc::c_void,
                buf.len() as libc::size_t,
                0,
                options,
            )
        },
    };

    if res < 0 {
        Err(linux_error(io::Error::last_os_error()))
    } else {
        Ok(())
    }
}

fn set_host_stat(
    file: &InodeHandle,
    _owner: Option<(u32, u32)>,
    mode: Option<u32>,
) -> io::Result<()> {
    // We're only using set_host_stat for LinuxSimplified semantics, and in this
    // mode we ignore the host's owner bits, so don't attempt to write them here.

    if let Some(mode) = mode {
        let res = match file {
            InodeHandle::Path(path) => unsafe { libc::chmod(path.as_ptr(), mode as u16) },
            InodeHandle::Fd(fd) => unsafe { libc::fchmod(*fd, mode as u16) },
        };

        if res < 0 {
            return Err(linux_error(io::Error::last_os_error()));
        }
    }

    Ok(())
}

fn set_stat(
    ctx: &Context,
    semantics: PermissionSemantics,
    file: &InodeHandle,
    st: Option<bindings::stat64>,
    owner: Option<(u32, u32)>,
    mode: Option<u32>,
) -> io::Result<()> {
    match semantics {
        PermissionSemantics::LinuxComplete => set_xattr_stat(ctx, file, st, owner, mode),
        PermissionSemantics::LinuxSimplified => set_host_stat(file, owner, mode),
    }
}

fn stat_xattr_common(
    st: &mut bindings::stat64,
    uid: Option<u32>,
    gid: Option<u32>,
    mode: Option<u32>,
) -> io::Result<bindings::stat64> {
    if let Some(uid) = uid {
        st.st_uid = uid;
    }
    if let Some(gid) = gid {
        st.st_gid = gid;
    }
    if let Some(mode) = mode {
        if mode as u16 & libc::S_IFMT == 0 {
            st.st_mode = (st.st_mode & libc::S_IFMT) | mode as u16;
        } else {
            st.st_mode = mode as u16;
        }
    }

    Ok(*st)
}

fn fstat(
    ctx: &Context,
    semantics: PermissionSemantics,
    fd: RawFd,
    host: bool,
) -> io::Result<bindings::stat64> {
    let mut st = MaybeUninit::<bindings::stat64>::zeroed();

    // Safe because the kernel will only write data in `st` and we check the return
    // value.
    let res = unsafe { libc::fstat(fd, st.as_mut_ptr()) };
    if res >= 0 {
        // Safe because the kernel guarantees that the struct is now fully initialized.
        let mut st = unsafe { st.assume_init() };
        if !host {
            match semantics {
                PermissionSemantics::LinuxComplete => {
                    let (uid, gid, mode) = get_xattr_fstat(fd, st)?;
                    stat_xattr_common(&mut st, uid, gid, mode)
                }
                PermissionSemantics::LinuxSimplified => {
                    st.st_uid = ctx.uid;
                    st.st_gid = ctx.gid;
                    Ok(st)
                }
            }
        } else {
            Ok(st)
        }
    } else {
        Err(linux_error(io::Error::last_os_error()))
    }
}

fn lstat(
    ctx: &Context,
    semantics: PermissionSemantics,
    c_path: &CString,
    host: bool,
) -> io::Result<bindings::stat64> {
    let mut st = MaybeUninit::<bindings::stat64>::zeroed();

    // Safe because the kernel will only write data in `st` and we check the return
    // value.
    let res = unsafe { libc::lstat(c_path.as_ptr(), st.as_mut_ptr()) };
    if res < 0 {
        return Err(linux_error(io::Error::last_os_error()));
    }
    // Safe because the kernel guarantees that the struct is now fully initialized.
    let st = unsafe { st.assume_init() };
    if host {
        Ok(st)
    } else {
        with_guest_owner(ctx, semantics, c_path, st)
    }
}

fn fstat_flags(fd: RawFd) -> u32 {
    let mut st = MaybeUninit::<bindings::stat64>::zeroed();
    // SAFETY: the kernel only writes into `st`, which is valid when zeroed.
    unsafe {
        libc::fstat(fd, st.as_mut_ptr());
        st.assume_init().st_flags
    }
}

fn with_guest_owner(
    ctx: &Context,
    semantics: PermissionSemantics,
    c_path: &CString,
    mut st: bindings::stat64,
) -> io::Result<bindings::stat64> {
    match semantics {
        PermissionSemantics::LinuxComplete => {
            let (uid, gid, mode) = get_xattr_lstat(c_path, st)?;
            stat_xattr_common(&mut st, uid, gid, mode)
        }
        PermissionSemantics::LinuxSimplified => {
            st.st_uid = ctx.uid;
            st.st_gid = ctx.gid;
            Ok(st)
        }
    }
}

fn istat(
    ctx: &Context,
    semantics: PermissionSemantics,
    ihandle: &InodeHandle,
    host: bool,
) -> io::Result<bindings::stat64> {
    match ihandle {
        InodeHandle::Fd(fd) => fstat(ctx, semantics, *fd, host),
        InodeHandle::Path(ref c_path) => lstat(ctx, semantics, c_path, host),
    }
}

/// The caching policy that the file system should report to the FUSE client. By default the FUSE
/// protocol uses close-to-open consistency. This means that any cached contents of the file are
/// invalidated the next time that file is opened.
#[derive(Debug, Default, Clone)]
pub enum CachePolicy {
    /// The client should never cache file data and all I/O should be directly forwarded to the
    /// server. This policy must be selected when file contents may change without the knowledge of
    /// the FUSE client (i.e., the file system does not have exclusive access to the directory).
    Never,

    /// The client is free to choose when and how to cache file data. This is the default policy and
    /// uses close-to-open consistency as described in the enum documentation.
    #[default]
    Auto,

    /// The client should always cache file data. This means that the FUSE client will not
    /// invalidate any cached data that was returned by the file system the last time the file was
    /// opened. This policy should only be selected when the file system has exclusive access to the
    /// directory.
    Always,
}

impl FromStr for CachePolicy {
    type Err = &'static str;

    fn from_str(s: &str) -> Result<Self, Self::Err> {
        match s {
            "never" | "Never" | "NEVER" => Ok(CachePolicy::Never),
            "auto" | "Auto" | "AUTO" => Ok(CachePolicy::Auto),
            "always" | "Always" | "ALWAYS" => Ok(CachePolicy::Always),
            _ => Err("invalid cache policy"),
        }
    }
}

/// The permission semantics to be emulated by this file system personality.
#[derive(Debug, Default, Clone, Copy)]
pub enum PermissionSemantics {
    /// Be as close as possible to the common semantics of Linux file systems.
    #[default]
    LinuxComplete,

    /// As `LinuxComplete`, with the following simplifications:
    ///  - Extended attributes are not supported.
    ///  - Idmaps are not supported.
    ///  - Ownership bits are ignored, always returning the uid/gid from the process
    ///    requesting the operation within the guest (obtained from `Context`).
    ///  - Permissions bits are stored in the host, not as extended attributes.
    LinuxSimplified,
}

impl TryFrom<u32> for PermissionSemantics {
    type Error = ();

    fn try_from(semantics: u32) -> Result<Self, Self::Error> {
        match semantics {
            0 => Ok(PermissionSemantics::LinuxComplete),
            1 => Ok(PermissionSemantics::LinuxSimplified),
            _ => Err(()),
        }
    }
}

/// Options that configure the behavior of the file system.
#[derive(Debug, Clone)]
pub struct Config {
    /// How long the FUSE client should consider directory entries to be valid. If the contents of a
    /// directory can only be modified by the FUSE client (i.e., the file system has exclusive
    /// access), then this should be a large value.
    ///
    /// The default value for this option is 5 seconds.
    pub entry_timeout: Duration,

    /// How long the FUSE client should consider file and directory attributes to be valid. If the
    /// attributes of a file or directory can only be modified by the FUSE client (i.e., the file
    /// system has exclusive access), then this should be set to a large value.
    ///
    /// The default value for this option is 5 seconds.
    pub attr_timeout: Duration,

    /// The caching policy the file system should use. See the documentation of `CachePolicy` for
    /// more details.
    pub cache_policy: CachePolicy,

    /// Whether the file system should enabled writeback caching. This can improve performance as it
    /// allows the FUSE client to cache and coalesce multiple writes before sending them to the file
    /// system. However, enabling this option can increase the risk of data corruption if the file
    /// contents can change without the knowledge of the FUSE client (i.e., the server does **NOT**
    /// have exclusive access). Additionally, the file system should have read access to all files
    /// in the directory it is serving as the FUSE client may send read requests even for files
    /// opened with `O_WRONLY`.
    ///
    /// Therefore callers should only enable this option when they can guarantee that: 1) the file
    /// system has exclusive access to the directory and 2) the file system has read permissions for
    /// all files in that directory.
    ///
    /// The default value for this option is `false`.
    pub writeback: bool,

    /// The path of the root directory.
    ///
    /// The default is `/`.
    pub root_dir: String,

    /// Whether the file system should support Extended Attributes (xattr). Enabling this feature may
    /// have a significant impact on performance, especially on write parallelism. This is the result
    /// of FUSE attempting to remove the special file privileges after each write request.
    ///
    /// The default value for this options is `false`.
    pub xattr: bool,

    /// Optional file descriptor for /proc/self/fd. Callers can obtain a file descriptor and pass it
    /// here, so there's no need to open it in PassthroughFs::new(). This is specially useful for
    /// sandboxing.
    ///
    /// The default is `None`.
    pub proc_sfd_rawfd: Option<RawFd>,

    /// ID of this filesystem to uniquely identify exports. Not supported for macos.
    pub export_fsid: u64,

    /// Table of exported FDs to share with other subsystems. Not supported for macos.
    pub export_table: Option<ExportTable>,

    /// The permission semantics to be emulated. See the documentation for `PermissionSemantics` for
    /// more details.
    pub semantics: PermissionSemantics,
}

impl Default for Config {
    fn default() -> Self {
        Config {
            entry_timeout: Duration::from_secs(5),
            attr_timeout: Duration::from_secs(5),
            cache_policy: Default::default(),
            writeback: false,
            root_dir: String::from("/"),
            xattr: true,
            proc_sfd_rawfd: None,
            export_fsid: 0,
            export_table: None,
            semantics: PermissionSemantics::LinuxComplete,
        }
    }
}

/// A file system that simply "passes through" all requests it receives to the underlying file
/// system. To keep the implementation simple it servers the contents of its root directory. Users
/// that wish to serve only a specific directory should set up the environment so that that
/// directory ends up as the root of the file system process. One way to accomplish this is via a
/// combination of mount namespaces and the pivot_root system call.
pub struct PassthroughFs {
    inodes: RwLock<MultikeyBTreeMap<Inode, InodeAltKey, Arc<InodeData>>>,
    inode_alloc: Arc<InodeAllocator>,

    handles: RwLock<BTreeMap<Handle, Arc<HandleData>>>,
    next_handle: AtomicU64,

    // Listings for readdir without an open handle, once the guest stopped sending OPENDIR, by
    // listing id, with their directory. Each entry's offset carries the id in its high bits, so
    // every reader keeps its own listing.
    dir_snapshots: Mutex<BTreeMap<u64, Listing>>,
    host_events: AtomicU64,
    next_listing: AtomicU64,

    ro_fds: Mutex<RoFdCache>,
    // Most recently used last.
    dir_fds: Mutex<VecDeque<(Inode, Arc<File>)>>,

    map_windows: Mutex<HashMap<u64, u64>>,

    // Whether writeback caching is enabled for this directory. This will only be true when
    // `cfg.writeback` is true and `init` was called with `FsOptions::WRITEBACK_CACHE`.
    writeback: AtomicBool,
    announce_submounts: AtomicBool,
    // True only while a guest agent receives host change notifications.
    long_timeouts_safe: AtomicBool,
    cfg: Config,
}

// Without host change notifications, the guest sees host edits only once its cache times out.
const UNNOTIFIED_TIMEOUT: Duration = Duration::from_secs(1);

impl PassthroughFs {
    pub fn new(cfg: Config, inode_alloc: Arc<InodeAllocator>) -> io::Result<PassthroughFs> {
        let root = CString::new(cfg.root_dir.as_str()).expect("CString::new failed");

        // Safe because this doesn't modify any memory and we check the return value.
        let fd = unsafe {
            libc::openat(
                libc::AT_FDCWD,
                root.as_ptr(),
                libc::O_NOFOLLOW | libc::O_CLOEXEC,
            )
        };
        if fd < 0 {
            return Err(linux_error(io::Error::last_os_error()));
        }

        unsafe { libc::close(fd) };

        Ok(PassthroughFs {
            inodes: RwLock::new(MultikeyBTreeMap::new()),
            inode_alloc,

            handles: RwLock::new(BTreeMap::new()),
            next_handle: AtomicU64::new(1),

            dir_snapshots: Mutex::new(BTreeMap::new()),
            host_events: AtomicU64::new(0),
            next_listing: AtomicU64::new(0),

            ro_fds: Mutex::new(RoFdCache::new(ro_fd_cache_capacity())),
            dir_fds: Mutex::new(VecDeque::new()),

            map_windows: Mutex::new(HashMap::new()),

            writeback: AtomicBool::new(false),
            announce_submounts: AtomicBool::new(false),
            long_timeouts_safe: AtomicBool::new(false),
            cfg,
        })
    }

    /// Whether the guest receives host change notifications. Until it does, attribute and entry
    /// timeouts are capped at one second.
    pub fn set_notified(&self, notified: bool) {
        self.long_timeouts_safe.store(notified, Ordering::Relaxed);
    }

    /// Whether the guest negotiated the writeback cache.
    pub fn writeback(&self) -> bool {
        self.writeback.load(Ordering::Relaxed)
    }

    /// The attribute and entry timeouts for a reply.
    pub(super) fn timeouts(&self) -> (Duration, Duration) {
        let (attr, entry) = (self.cfg.attr_timeout, self.cfg.entry_timeout);
        if self.long_timeouts_safe.load(Ordering::Relaxed) {
            (attr, entry)
        } else {
            (attr.min(UNNOTIFIED_TIMEOUT), entry.min(UNNOTIFIED_TIMEOUT))
        }
    }

    /// To be called before looking up the inodes that new events are about.
    pub fn note_host_events(&self) {
        self.host_events.fetch_add(1, Ordering::SeqCst);
    }

    /// What is at a host path: `None` if nothing, else the inode the guest knows it by, if any.
    pub fn host_inode(&self, path: &Path) -> Option<Option<Inode>> {
        let st = std::fs::symlink_metadata(path).ok()?;
        let altkey = InodeAltKey {
            ino: st.ino(),
            dev: st.dev() as i32,
        };
        Some(
            self.inodes
                .read()
                .unwrap()
                .get_alt(&altkey)
                .map(|d| d.inode),
        )
    }

    /// The inodes whose cached data INC_EPOCH leaves alone, each once and with whether it is a
    /// directory: the files the guest holds open, and the directories it knows, whose listings it
    /// may cache without an open handle.
    pub fn epoch_survivors(&self) -> BTreeMap<Inode, bool> {
        let mut inodes: BTreeMap<Inode, bool> = self
            .handles
            .read()
            .unwrap()
            .values()
            .map(|h| (h.inode, false))
            .collect();
        let known = self.inodes.read().unwrap();
        inodes.extend(known.values().filter(|d| d.is_dir).map(|d| (d.inode, true)));
        inodes
    }

    fn inode_to_handle(&self, inode: Inode, supports_fd: bool) -> io::Result<InodeHandle> {
        debug!("inode_to_handle: inode={inode}");
        let data = self
            .inodes
            .read()
            .unwrap()
            .get(&inode)
            .cloned()
            .ok_or_else(ebadf)?;

        let cstr =
            CString::new(format!("/.vol/{}/{}", data.dev, data.ino)).map_err(|_| einval())?;
        debug!("inode_to_handle: path={}", cstr.to_string_lossy());

        if supports_fd {
            let unlinked_fd = data.unlinked_fd.load(Ordering::Acquire);
            if unlinked_fd >= 0 {
                return Ok(InodeHandle::Fd(unlinked_fd as RawFd));
            }
        }

        Ok(InodeHandle::Path(cstr))
    }

    // A volfs path stops resolving once its inode loses its last link on the host, for example
    // when a directory is replaced. ESTALE makes the guest look the path up again instead of
    // failing with ENOENT until its cached entry expires.
    fn stale_if_unlinked(&self, inode: Inode, err: io::Error) -> io::Error {
        if err.raw_os_error() != Some(libc::ENOENT) {
            return err;
        }
        match self.inode_to_handle(inode, true) {
            Ok(InodeHandle::Path(path)) => {
                let mut st = MaybeUninit::<libc::stat>::uninit();
                if unsafe { libc::lstat(path.as_ptr(), st.as_mut_ptr()) } < 0
                    && io::Error::last_os_error().raw_os_error() == Some(libc::ENOENT)
                {
                    estale()
                } else {
                    err
                }
            }
            _ => err,
        }
    }

    fn name_to_path(&self, parent: Inode, name: &CStr) -> io::Result<CString> {
        debug!(
            "name_to_path: parent={} name={}",
            parent,
            name.to_string_lossy()
        );
        let data = self
            .inodes
            .read()
            .unwrap()
            .get(&parent)
            .cloned()
            .ok_or_else(ebadf)?;

        let cstr = CString::new(format!(
            "/.vol/{}/{}/{}",
            data.dev,
            data.ino,
            name.to_string_lossy()
        ))
        .map_err(|_| einval())?;
        debug!("name_to_path: path={}", cstr.to_string_lossy());
        Ok(cstr)
    }

    fn host_entry(&self, parent: Inode, name: &CStr) -> io::Result<HostEntry> {
        if let Some(dir) = self.dir_fd(parent) {
            return Ok(HostEntry {
                dir: Some(dir),
                path: name.to_owned(),
            });
        }
        Ok(HostEntry {
            dir: None,
            path: self.name_to_path(parent, name)?,
        })
    }

    fn dir_fd(&self, inode: Inode) -> Option<Arc<File>> {
        {
            let mut fds = self.dir_fds.lock().unwrap();
            if let Some(i) = fds.iter().rposition(|(cached, _)| *cached == inode) {
                let entry = fds.remove(i)?;
                let dir = entry.1.clone();
                fds.push_back(entry);
                return Some(dir);
            }
        }
        let InodeHandle::Path(path) = self.inode_to_handle(inode, true).ok()? else {
            return None;
        };
        // O_EVTONLY: a cached directory must not keep its volume from being ejected.
        let fd = unsafe {
            libc::open(
                path.as_ptr(),
                libc::O_EVTONLY | libc::O_DIRECTORY | libc::O_CLOEXEC,
            )
        };
        if fd < 0 {
            return None;
        }
        // Safe because we just opened this fd.
        let dir = Arc::new(unsafe { File::from_raw_fd(fd) });
        let mut fds = self.dir_fds.lock().unwrap();
        let evicted = (fds.len() >= DIR_FD_CACHE).then(|| fds.pop_front());
        fds.push_back((inode, dir.clone()));
        drop(fds);
        drop(evicted);
        Some(dir)
    }

    fn open_inode(&self, inode: Inode, mut flags: i32) -> io::Result<File> {
        // When writeback caching is enabled, the kernel may send read requests even if the
        // userspace program opened the file write-only. So we need to ensure that we have opened
        // the file for reading as well as writing.
        let writeback = self.writeback.load(Ordering::Relaxed);
        if writeback && flags & libc::O_ACCMODE == libc::O_WRONLY {
            flags &= !libc::O_ACCMODE;
            flags |= libc::O_RDWR;
        }

        // When writeback caching is enabled the kernel is responsible for handling `O_APPEND`.
        // However, this breaks atomicity as the file may have changed on disk, invalidating the
        // cached copy of the data in the kernel and the offset that the kernel thinks is the end of
        // the file. Just allow this for now as it is the user's responsibility to enable writeback
        // caching only for directories that are not shared. It also means that we need to clear the
        // `O_APPEND` flag.
        if writeback && flags & libc::O_APPEND != 0 {
            flags &= !libc::O_APPEND;
        }

        let ihandle = self.inode_to_handle(inode, true)?;
        let fd = match ihandle {
            InodeHandle::Path(c_path) => unsafe {
                libc::open(
                    c_path.as_ptr(),
                    (flags | libc::O_CLOEXEC) & (!libc::O_NOFOLLOW) & (!libc::O_EXLOCK),
                )
            },
            // Check if we have recently unlinked the inode and kept open a file descriptor to it.
            InodeHandle::Fd(fd) => unsafe { libc::dup(fd) },
        };
        if fd < 0 {
            return Err(self.stale_if_unlinked(inode, linux_error(io::Error::last_os_error())));
        }

        // Safe because we just opened this fd.
        Ok(unsafe { File::from_raw_fd(fd) })
    }

    fn do_readdir<F>(
        &self,
        inode: Inode,
        handle: Handle,
        size: u32,
        offset: u64,
        plus: bool,
        add_entry: F,
    ) -> io::Result<()>
    where
        F: FnMut(DirEntry, Option<bindings::stat64>) -> io::Result<usize>,
    {
        if size == 0 {
            return Ok(());
        }

        if handle == 0 {
            return self.do_readdir_without_handle(inode, size, offset, plus, add_entry);
        }

        let data = self
            .handles
            .read()
            .unwrap()
            .get(&handle)
            .filter(|hd| hd.inode == inode)
            .cloned()
            .ok_or_else(ebadf)?;

        let mut ds = data.dirstream.lock().unwrap();

        // We use offset == 0 as an indicator of this being either a fresh directory
        // stream or a stream that has been rewound. If that's the case, make sure
        // the cache will be refreshed.
        if offset == 0 && ds.ready {
            let fd = data.file.write().unwrap().as_raw_fd();
            unsafe { libc::lseek(fd, 0, libc::SEEK_SET) };
            ds.entries.clear();
            ds.ready = false;
        }

        if !ds.ready {
            // Fill the cache on first call
            if let Err(e) = ds.fill_from_fd(data.file.write().unwrap().as_raw_fd()) {
                if ds.entries.is_empty() {
                    return Err(e);
                }
                // If we got some valid entries before error happened,
                // treat this partial read as success and just log
                // the error.
                warn!("virtio-fs: error in readdir {}: {:?}", inode, e);
            }
            ds.ready = true;
        }

        emit_dir_entries(&ds, offset, &[], add_entry);
        Ok(())
    }

    // A read at offset 0 takes a new listing; sending its last entry, or reading past it, drops it.
    // Equal listings must get equal offsets: after a reader that stopped early, Linux completes its
    // readdir cache only from the offset that reader reached.
    fn do_readdir_without_handle<F>(
        &self,
        inode: Inode,
        size: u32,
        offset: u64,
        plus: bool,
        mut add_entry: F,
    ) -> io::Result<()>
    where
        F: FnMut(DirEntry, Option<bindings::stat64>) -> io::Result<usize>,
    {
        let (id, index) = (offset >> LISTING_SHIFT, offset & LISTING_INDEX_MASK);
        if id == LISTING_END {
            return Ok(());
        }
        let known = if offset == 0 {
            None
        } else {
            let listings = self.dir_snapshots.lock().unwrap();
            listings
                .values()
                .find(|l| l.inode == inode && l.id == id)
                .map(|l| (id, l.stream.clone()))
        };
        // Attributes go only into the reply they were read for: the guest takes them as of its request.
        let mut attributes = Vec::new();
        let (id, ds) = match known {
            Some(known) => known,
            // Also for a reader whose listing was dropped: it goes on in a new one.
            None => self.take_listing(inode, plus.then_some(&mut attributes))?,
        };

        // Linux asks for a page even if the program has room for less. Such a reader may come back for
        // entries it was already sent.
        let takes_all = size > GUEST_PAGE;
        let len = ds.entries.len() as u64;
        let mut done = index >= len;
        emit_dir_entries(&ds, index, &attributes, |mut entry, st| {
            let last = takes_all && entry.offset == len;
            entry.offset |= if last { LISTING_END } else { id } << LISTING_SHIFT;
            let added = add_entry(entry, st)?;
            done |= last && added > 0;
            Ok(added)
        });
        if done {
            let mut listings = self.dir_snapshots.lock().unwrap();
            let found = listings
                .iter_mut()
                .find(|(_, l)| l.inode == inode && l.id == id);
            if let Some((&key, listing)) = found {
                listing.readers -= 1;
                if listing.readers == 0 {
                    listings.remove(&key);
                }
            }
        }
        Ok(())
    }

    fn take_listing(
        &self,
        inode: Inode,
        attributes: Option<&mut Vec<Option<bindings::stat64>>>,
    ) -> io::Result<(u64, Arc<DirStream>)> {
        let mut ds = DirStream::new();
        let dir = self.open_inode(inode, libc::O_RDONLY)?;
        let fd = dir.as_raw_fd();
        let filled = attributes.filter(|_| is_apfs(fd)).and_then(|attributes| {
            *attributes = ds.fill_with_attributes(fd).ok()?;
            Some(())
        });
        if let Err(e) = filled.map_or_else(|| ds.fill_from_fd(fd), Ok) {
            if ds.entries.is_empty() {
                return Err(e);
            }
            warn!("virtio-fs: error in readdir {}: {:?}", inode, e);
        }
        let id = ds.content_id();

        let mut listings = self.dir_snapshots.lock().unwrap();
        if let Some(l) = listings
            .values_mut()
            .find(|l| l.inode == inode && l.id == id)
        {
            // Equal ids mean equal entries, so `attributes` fits this stream too.
            l.readers += 1;
            return Ok((id, l.stream.clone()));
        }
        while listings.len() >= MAX_LISTINGS {
            listings.pop_first();
        }
        let stream = Arc::new(ds);
        let listing = Listing {
            inode,
            id,
            readers: 1,
            stream: stream.clone(),
        };
        listings.insert(self.next_listing.fetch_add(1, Ordering::Relaxed), listing);
        Ok((id, stream))
    }

    /// Drops references the guest gave up. Inodes that go away take their fds and listings with
    /// them; those are closed after the inode map is unlocked, as close() can take long.
    fn forget_inodes(&self, requests: impl IntoIterator<Item = (Inode, u64)>) {
        let gone: Vec<Arc<InodeData>> = {
            let mut inodes = self.inodes.write().unwrap();
            requests
                .into_iter()
                .filter_map(|(inode, count)| forget_one(&mut inodes, inode, count))
                .collect()
        };
        for data in gone {
            let cached = self.ro_fds.lock().unwrap().fds.remove(&data.inode);
            drop(cached);
            self.dir_fds
                .lock()
                .unwrap()
                .retain(|(i, _)| *i != data.inode);
            self.dir_snapshots
                .lock()
                .unwrap()
                .retain(|_, l| l.inode != data.inode);
        }
    }

    fn open_inode_read_only(&self, inode: Inode, flags: i32) -> io::Result<File> {
        {
            let mut cache = self.ro_fds.lock().unwrap();
            if let Some(file) = cache.fds.get(&inode) {
                // Our fd keeps a file alive after the host removed or replaced it; then the guest
                // must see it gone, as it would through open().
                match file.metadata() {
                    Ok(m) if m.nlink() > 0 => return file.try_clone().map_err(linux_error),
                    _ => {
                        cache.fds.remove(&inode);
                    }
                }
            }
        }

        let file = self.open_inode(inode, flags)?;
        if let Ok(dup) = file.try_clone() {
            self.ro_fds.lock().unwrap().insert(inode, dup);
        }
        Ok(file)
    }

    fn do_open(
        &self,
        ctx: &Context,
        inode: Inode,
        kill_priv: bool,
        flags: u32,
        directory: bool,
    ) -> io::Result<(Option<Handle>, OpenOptions)> {
        let flags = self.parse_open_flags(flags as i32);

        let file = self.open_file(inode, flags, directory)?;

        // If O_TRUNC and kill_priv (OPEN_KILL_SUIDGID), clear security.capability and suid/sgid
        if (flags & libc::O_TRUNC) != 0 && kill_priv {
            let fd = file.read().unwrap().as_raw_fd();
            let ihandle = InodeHandle::Fd(fd);

            remove_security_capability(&ihandle);

            if let Ok(st) = fstat(ctx, self.cfg.semantics, fd, false) {
                let new_mode = clear_suid_sgid(st.st_mode as u32);
                if new_mode != st.st_mode as u32 {
                    if let Err(err) = set_stat(
                        ctx,
                        self.cfg.semantics,
                        &ihandle,
                        Some(st),
                        None,
                        Some(new_mode),
                    ) {
                        error!("Couldn't clear suid/sgid for inode {inode}: {err}");
                    }
                }
            }
        }

        let handle = self.next_handle.fetch_add(1, Ordering::Relaxed);
        let data = HandleData {
            inode,
            file,
            dirstream: Mutex::new(DirStream::new()),
        };

        self.handles.write().unwrap().insert(handle, Arc::new(data));

        let read_only = flags & libc::O_ACCMODE == libc::O_RDONLY;
        Ok((
            Some(handle),
            open_options(&self.cfg.cache_policy, directory, read_only),
        ))
    }

    fn open_file(
        &self,
        inode: Inode,
        flags: i32,
        directory: bool,
    ) -> io::Result<Arc<RwLock<File>>> {
        // A directory handle reads its entries at the descriptor offset, so it cannot share one.
        let shareable =
            !directory && flags & libc::O_ACCMODE == libc::O_RDONLY && flags & libc::O_TRUNC == 0;
        if !shareable {
            return Ok(Arc::new(RwLock::new(self.open_inode(inode, flags)?)));
        }

        let data = self
            .inodes
            .read()
            .unwrap()
            .get(&inode)
            .cloned()
            .ok_or_else(ebadf)?;
        let mut shared = data.read_only_file.lock().unwrap();
        if let Some(file) = shared.upgrade() {
            // Like the read-only fd cache: a file the host removed or replaced must look gone.
            if file.read().unwrap().metadata().is_ok_and(|m| m.nlink() > 0) {
                return Ok(file);
            }
        }
        let plain_read = flags & !(libc::O_CLOEXEC | libc::O_NOFOLLOW) == libc::O_RDONLY;
        let file = if plain_read {
            self.open_inode_read_only(inode, flags)?
        } else {
            self.open_inode(inode, flags)?
        };
        let file = Arc::new(RwLock::new(file));
        *shared = Arc::downgrade(&file);
        Ok(file)
    }

    fn do_release(&self, inode: Inode, handle: Handle) -> io::Result<()> {
        // Dropping the last `Arc` closes the file, which is slow after a write, so it must happen
        // after the table is unlocked.
        let _released = {
            let mut handles = self.handles.write().unwrap();
            match handles.entry(handle) {
                btree_map::Entry::Occupied(e) if e.get().inode == inode => e.remove(),
                _ => return Err(ebadf()),
            }
        };
        Ok(())
    }

    fn do_getattr(
        &self,
        ctx: &Context,
        inode: Inode,
        handle: Option<Handle>,
    ) -> io::Result<(bindings::stat64, Duration)> {
        let fstat_open = |hd: &HandleData| {
            fstat(
                ctx,
                self.cfg.semantics,
                hd.file.read().unwrap().as_raw_fd(),
                false,
            )
        };
        let held = handle.and_then(|h| {
            let handles = self.handles.read().unwrap();
            handles.get(&h).filter(|hd| hd.inode == inode).cloned()
        });
        // A file the host replaced or removed loses its volfs path, but the guest may still hold it
        // open; serve that file through the open fd, as a local file system would.
        let any_open = || {
            let handles = self.handles.read().unwrap();
            handles.values().find(|hd| hd.inode == inode).cloned()
        };
        let st = if let Some(hd) = held {
            fstat_open(&hd)?
        } else {
            match self.inode_to_handle(inode, true)? {
                InodeHandle::Path(c_path) => match lstat(ctx, self.cfg.semantics, &c_path, false) {
                    Ok(st) => st,
                    Err(e) => match any_open() {
                        Some(hd) if e.raw_os_error() == Some(libc::ENOENT) => fstat_open(&hd)?,
                        _ => return Err(self.stale_if_unlinked(inode, e)),
                    },
                },
                InodeHandle::Fd(fd) => fstat(ctx, self.cfg.semantics, fd, false)?,
            }
        };

        Ok((st, self.timeouts().0))
    }

    /// An fd that keeps the inode at `path` usable once an unlink or rename drops its last link,
    /// after which its volfs path no longer resolves (closed with the `InodeData`). The guest can only
    /// reach an unlinked file through a handle it holds open, so a file is kept as a dup of that
    /// handle's fd, which spares a host open() on every unlink; a directory is opened, since a
    /// guest process may still sit in it. An inode with another link keeps its volfs path, and a
    /// stored fd would replace every later open of that other name.
    fn keep_unlinked(&self, dirfd: RawFd, path: &CStr) -> Option<RawFd> {
        let mut st = MaybeUninit::<libc::stat>::uninit();
        if unsafe {
            libc::fstatat(
                dirfd,
                path.as_ptr(),
                st.as_mut_ptr(),
                libc::AT_SYMLINK_NOFOLLOW,
            )
        } < 0
        {
            return None;
        }
        let st = unsafe { st.assume_init() };
        if st.st_mode & libc::S_IFMT != libc::S_IFDIR && st.st_nlink > 1 {
            return None;
        }
        let fd = if st.st_mode & libc::S_IFMT == libc::S_IFDIR {
            unsafe { libc::openat(dirfd, path.as_ptr(), libc::O_NOFOLLOW | libc::O_CLOEXEC) }
        } else {
            let altkey = InodeAltKey {
                ino: st.st_ino,
                dev: st.st_dev,
            };
            let inode = self.inodes.read().unwrap().get_alt(&altkey)?.inode;
            let handles = self.handles.read().unwrap();
            let open = handles.values().find(|hd| hd.inode == inode)?;
            let fd = open.file.read().unwrap().as_raw_fd();
            unsafe { libc::dup(fd) }
        };
        (fd >= 0).then_some(fd)
    }

    fn store_unlinked_fd(&self, ctx: &Context, unlinked_fd: RawFd) -> io::Result<bool> {
        let st = fstat(ctx, self.cfg.semantics, unlinked_fd, true)?;
        let altkey = InodeAltKey {
            ino: st.st_ino,
            dev: st.st_dev,
        };
        // Hold the read lock across the swap: dropping it earlier would let a
        // concurrent `forget` remove this inode (closing its then-`-1`
        // `unlinked_fd`) between our lookup and swap, leaking the fd we store.
        let inodes = self.inodes.read().unwrap();
        if let Some(data) = inodes.get_alt(&altkey) {
            // Swap rather than store so that if this inode already had a
            // preserved fd (e.g. another hard link was unlinked/overwritten
            // earlier), we recover and close it instead of leaking it.
            let old_fd = data.unlinked_fd.swap(unlinked_fd as i64, Ordering::AcqRel);
            if old_fd >= 0 {
                unsafe { libc::close(old_fd as RawFd) };
            }
            // The tracked inode now owns `unlinked_fd` (closed with its `InodeData`).
            Ok(true)
        } else {
            // No tracked inode for this (dev, ino): the caller keeps ownership
            // of `unlinked_fd` and must close it to avoid a leak.
            Ok(false)
        }
    }

    fn do_unlink(
        &self,
        ctx: Context,
        parent: Inode,
        name: &CStr,
        flags: libc::c_int,
    ) -> io::Result<()> {
        let entry = self.host_entry(parent, name)?;
        let unlinked_fd = self.keep_unlinked(entry.dirfd(), &entry.path);

        // Safe because this doesn't modify any memory and we check the return value.
        let res = unsafe { libc::unlinkat(entry.dirfd(), entry.path.as_ptr(), flags) };
        let err = io::Error::last_os_error();

        if res == 0 {
            if let Some(unlinked_fd) = unlinked_fd {
                match self.store_unlinked_fd(&ctx, unlinked_fd) {
                    // The tracked inode took ownership of the fd.
                    Ok(true) => {}
                    // No tracked inode: we still own the fd and must close it.
                    Ok(false) => unsafe {
                        libc::close(unlinked_fd);
                    },
                    Err(err) => {
                        unsafe { libc::close(unlinked_fd) };
                        warn!("Couldn't store unlinked fd \"{}\": {err}", unlinked_fd);
                    }
                }
            }
            Ok(())
        } else {
            if let Some(unlinked_fd) = unlinked_fd {
                unsafe { libc::close(unlinked_fd) };
            }
            Err(linux_error(err))
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn mknod_complete(
        &self,
        ctx: Context,
        parent: Inode,
        name: &CStr,
        mode: u32,
        _rdev: u32,
        umask: u32,
        extensions: Extensions,
    ) -> io::Result<Entry> {
        let c_path = self.name_to_path(parent, name)?;

        let fd = unsafe {
            libc::open(
                c_path.as_ptr(),
                libc::O_CREAT | libc::O_CLOEXEC | libc::O_NOFOLLOW,
                0o600,
            )
        };
        if fd < 0 {
            Err(linux_error(io::Error::last_os_error()))
        } else {
            let ihandle = InodeHandle::Fd(fd);

            // Set security context
            if let Some(secctx) = extensions.secctx {
                set_secctx(&ihandle, secctx, false)?
            };

            // For mknod, we're forced to store the mode as xattr even in
            // simplified mode, since macOS doesn't allow unprivileged users
            // to create special files (such as sockets or fifos) using mknod.
            if let Err(e) = set_xattr_stat(
                &ctx,
                &ihandle,
                None,
                Some((ctx.uid, ctx.gid)),
                Some(mode & !umask),
            ) {
                unsafe { libc::close(fd) };
                return Err(e);
            }

            unsafe { libc::close(fd) };
            self.do_lookup(ctx, parent, name, None)
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn mknod_simplified(
        &self,
        ctx: Context,
        parent: Inode,
        name: &CStr,
        mode: u32,
        rdev: u32,
        umask: u32,
        extensions: Extensions,
    ) -> io::Result<Entry> {
        let c_path = self.name_to_path(parent, name)?;

        // macOS doesn't allow us to create UNIX sockets using macOS, so we
        // have to resort to actually creating the socket ourselves and
        // dropping it.
        if (mode as u16 & libc::S_IFMT) == libc::S_IFSOCK {
            let path = c_path.to_str().map_err(|_| einval())?;
            let listener = UnixListener::bind(Path::new(path)).map_err(|_| einval())?;
            // Explicitly drop the listener to make it clear we aren't going
            // to use it. UnixListener's Drop doesn't remove the socket it
            // created, so we can reuse for the guest.
            drop(listener);
        } else {
            let res = unsafe { libc::mknod(c_path.as_ptr(), (mode & !umask) as u16, rdev as i32) };
            if res < 0 {
                return Err(linux_error(io::Error::last_os_error()));
            }
        }

        // Set security context
        if let Some(secctx) = extensions.secctx {
            let ihandle = InodeHandle::Path(c_path);
            set_secctx(&ihandle, secctx, false)?
        };
        self.do_lookup(ctx, parent, name, None)
    }

    /// `known`: what lstat() returned for `name`, and `host_events` before that.
    fn do_lookup(
        &self,
        ctx: Context,
        parent: Inode,
        name: &CStr,
        known: Option<(bindings::stat64, u64)>,
    ) -> io::Result<Entry> {
        let parent_data = self
            .inodes
            .read()
            .unwrap()
            .get(&parent)
            .cloned()
            .ok_or_else(ebadf)?;

        let c_path = self.name_to_path(parent, name)?;
        let events = || self.host_events.load(Ordering::SeqCst);
        let ask = || {
            lstat(&ctx, self.cfg.semantics, &c_path, false)
                .map_err(|e| self.stale_if_unlinked(parent, e))
        };
        let (st, before) = match known.filter(|(_, before)| *before == events()) {
            Some((st, before)) => (
                with_guest_owner(&ctx, self.cfg.semantics, &c_path, st)?,
                before,
            ),
            None => {
                let before = events();
                (ask()?, before)
            }
        };
        let entry = self.track_inode(st, parent_data.dev);
        if events() == before {
            return Ok(entry);
        }
        // An event about this file did not reach the guest if it was handled before the inode was
        // known. Its reference keeps it known until the second answer.
        let again = ask().map(|st| self.track_inode(st, parent_data.dev));
        self.forget_inodes([(entry.inode, 1)]);
        again
    }

    /// The entry for a file with these attributes, with one more reference to its inode.
    fn track_inode(&self, st: bindings::stat64, parent_dev: i32) -> Entry {
        let mut attr_flags: u32 = 0;

        if st.st_mode & libc::S_IFMT == libc::S_IFDIR
            && self.announce_submounts.load(Ordering::Relaxed)
            && (st.st_dev != parent_dev)
        {
            attr_flags |= fuse::ATTR_SUBMOUNT;
        }

        let altkey = InodeAltKey {
            ino: st.st_ino,
            dev: st.st_dev,
        };
        // `forget_one` drops an inode without references under the write lock, so the lock must cover
        // both finding the inode and taking the reference.
        let known = |inodes: &MultikeyBTreeMap<Inode, InodeAltKey, Arc<InodeData>>| {
            inodes.get_alt(&altkey).map(|data| {
                data.refcount.fetch_add(1, Ordering::Relaxed);
                data.inode
            })
        };
        let found = known(&self.inodes.read().unwrap());
        let inode = found.unwrap_or_else(|| {
            let mut inodes = self.inodes.write().unwrap();
            // Another lookup of the same file may have added it since.
            known(&inodes).unwrap_or_else(|| {
                let inode = self.inode_alloc.next();
                inodes.insert(
                    inode,
                    altkey,
                    Arc::new(InodeData {
                        inode,
                        ino: st.st_ino,
                        dev: st.st_dev,
                        refcount: AtomicU64::new(1),
                        unlinked_fd: AtomicI64::new(-1),
                        is_dir: st.st_mode & libc::S_IFMT == libc::S_IFDIR,
                        read_only_file: Mutex::new(Weak::new()),
                    }),
                );
                inode
            })
        });

        Entry {
            inode,
            generation: 0,
            attr: st,
            attr_flags,
            attr_timeout: self.timeouts().0,
            entry_timeout: self.timeouts().1,
        }
    }

    fn parse_open_flags(&self, flags: i32) -> i32 {
        let mut mflags: i32 = flags & 0b11;

        if (flags & bindings::LINUX_O_NONBLOCK) != 0 {
            mflags |= libc::O_NONBLOCK;
        }
        if (flags & bindings::LINUX_O_APPEND) != 0 {
            mflags |= libc::O_APPEND;
        }
        if (flags & bindings::LINUX_O_CREAT) != 0 {
            mflags |= libc::O_CREAT;
        }
        if (flags & bindings::LINUX_O_TRUNC) != 0 {
            mflags |= libc::O_TRUNC;
        }
        if (flags & bindings::LINUX_O_EXCL) != 0 {
            mflags |= libc::O_EXCL;
        }
        if (flags & bindings::LINUX_O_NOFOLLOW) != 0 {
            mflags |= libc::O_NOFOLLOW;
        }
        if (flags & bindings::LINUX_O_CLOEXEC) != 0 {
            mflags |= libc::O_CLOEXEC;
        }

        mflags
    }
}

fn emit_dir_entries<F>(
    ds: &DirStream,
    mut offset: u64,
    attributes: &[Option<bindings::stat64>],
    mut add_entry: F,
) where
    F: FnMut(DirEntry, Option<bindings::stat64>) -> io::Result<usize>,
{
    while let Some(entry) = ds.get_entry(offset) {
        let st = attributes.get(offset as usize).copied().flatten();
        offset += 1;

        let name = entry.name;
        match add_entry(entry, st) {
            Ok(0) => return,
            Ok(_) => {}
            Err(e) => {
                warn!(
                    "virtio-fs: error adding entry {}: {:?}",
                    String::from_utf8_lossy(name),
                    e
                );
                return;
            }
        }
    }
}

// The cached fds must leave room for everything else in the process, whose fd limit is often
// launchd's 256: raise it to what macOS allows, as virtiofsd does, and use a quarter of it.
fn ro_fd_cache_capacity() -> usize {
    let mut lim = libc::rlimit {
        rlim_cur: 0,
        rlim_max: 0,
    };
    let mut max_per_proc: libc::c_int = 0;
    let mut len = std::mem::size_of::<libc::c_int>();
    // SAFETY: getrlimit, sysctlbyname and setrlimit only write to the locals passed by pointer.
    unsafe {
        if libc::getrlimit(libc::RLIMIT_NOFILE, &mut lim) != 0 {
            return 0;
        }
        if libc::sysctlbyname(
            c"kern.maxfilesperproc".as_ptr(),
            &mut max_per_proc as *mut libc::c_int as *mut libc::c_void,
            &mut len,
            std::ptr::null_mut(),
            0,
        ) == 0
        {
            let want = lim.rlim_max.min(max_per_proc as libc::rlim_t);
            let raised = libc::rlimit {
                rlim_cur: want,
                rlim_max: lim.rlim_max,
            };
            if want > lim.rlim_cur && libc::setrlimit(libc::RLIMIT_NOFILE, &raised) == 0 {
                lim.rlim_cur = want;
            }
        }
    }
    (lim.rlim_cur / 4).min(RO_FD_CACHE_MAX as libc::rlim_t) as usize
}

fn open_options(cache_policy: &CachePolicy, directory: bool, read_only: bool) -> OpenOptions {
    let caching = match cache_policy {
        CachePolicy::Never if !directory => OpenOptions::DIRECT_IO,
        CachePolicy::Always => OpenOptions::KEEP_CACHE,
        _ => OpenOptions::empty(),
    };
    // FLUSH only dup()s and close()s the host fd: for a read-only file that reports nothing,
    // and this server holds no host locks that the close could drop.
    if read_only && !directory {
        caching | OpenOptions::NOFLUSH
    } else {
        caching
    }
}

fn do_set_secctx(file: &InodeHandle, secctx: &SecContext, options: i32) -> io::Result<()> {
    let ret = match file {
        InodeHandle::Path(path) => unsafe {
            libc::setxattr(
                path.as_ptr(),
                secctx.name.as_ptr(),
                secctx.secctx.as_ptr() as *const libc::c_void,
                secctx.secctx.len(),
                0,
                options,
            )
        },
        InodeHandle::Fd(fd) => unsafe {
            libc::fsetxattr(
                *fd,
                secctx.name.as_ptr(),
                secctx.secctx.as_ptr() as *const libc::c_void,
                secctx.secctx.len(),
                0,
                options,
            )
        },
    };

    if ret != 0 {
        Err(io::Error::last_os_error())
    } else {
        Ok(())
    }
}

fn set_secctx(file: &InodeHandle, secctx: SecContext, symlink: bool) -> io::Result<()> {
    let options = if symlink { libc::XATTR_NOFOLLOW } else { 0 };

    match do_set_secctx(file, &secctx, options) {
        Ok(()) => return Ok(()),
        Err(err) => {
            let err_os = err.raw_os_error();
            if err_os != Some(libc::EACCES) && err_os != Some(libc::EPERM) {
                return Err(linux_error(err));
            }
        }
    }

    // The file mode doesn't allow setting xattrs. Temporarily grant the owner
    // write permission, set the attribute, then restore the original mode.
    let mut st = MaybeUninit::<bindings::stat64>::zeroed();
    let ret = match file {
        InodeHandle::Path(path) => unsafe { libc::lstat(path.as_ptr(), st.as_mut_ptr()) },
        InodeHandle::Fd(fd) => unsafe { libc::fstat(*fd, st.as_mut_ptr()) },
    };
    if ret < 0 {
        return Err(linux_error(io::Error::last_os_error()));
    }
    let st = unsafe { st.assume_init() };

    let tmp_mode = st.st_mode | libc::S_IWUSR;
    let ret = match file {
        InodeHandle::Path(path) => unsafe { libc::chmod(path.as_ptr(), tmp_mode) },
        InodeHandle::Fd(fd) => unsafe { libc::fchmod(*fd, tmp_mode) },
    };
    if ret < 0 {
        let err = io::Error::last_os_error();
        error!("set_secctx: chmod failed: {}", err);
        return Err(linux_error(err));
    }

    let secctx_ret = do_set_secctx(file, &secctx, options);

    let ret = match file {
        InodeHandle::Path(path) => unsafe { libc::chmod(path.as_ptr(), st.st_mode) },
        InodeHandle::Fd(fd) => unsafe { libc::fchmod(*fd, st.st_mode) },
    };
    if ret < 0 {
        error!(
            "set_secctx: chmod restore failed: {}",
            io::Error::last_os_error()
        );
    }

    match secctx_ret {
        Ok(()) => Ok(()),
        Err(err) => Err(linux_error(err)),
    }
}

// Looking up a missing extended attribute costs APFS about 9 us, listing the names 2-3 us, and
// the guest asks for security.capability on every write that may have to drop privileges.
fn lacks_xattr(file: &InodeHandle, name: &CStr) -> bool {
    let mut names = [0u8; 1024];
    let len = match file {
        InodeHandle::Path(path) => unsafe {
            libc::listxattr(
                path.as_ptr(),
                names.as_mut_ptr() as *mut libc::c_char,
                names.len(),
                0,
            )
        },
        InodeHandle::Fd(fd) => unsafe {
            libc::flistxattr(*fd, names.as_mut_ptr() as *mut libc::c_char, names.len(), 0)
        },
    };
    // On error, including names that do not fit, the caller asks for the attribute itself.
    len >= 0
        && !names[..len as usize]
            .split(|b| *b == 0)
            .any(|n| n == name.to_bytes())
}

/// Remove the security.capability extended attribute
fn remove_security_capability(file: &InodeHandle) {
    let cap = CStr::from_bytes_with_nul(SECURITY_CAPABILITY).unwrap();
    if lacks_xattr(file, cap) {
        return;
    }
    let ret = match file {
        InodeHandle::Path(path) => unsafe {
            libc::removexattr(path.as_ptr(), SECURITY_CAPABILITY.as_ptr() as *const i8, 0)
        },
        InodeHandle::Fd(fd) => unsafe {
            libc::fremovexattr(*fd, SECURITY_CAPABILITY.as_ptr() as *const i8, 0)
        },
    };

    // ENOATTR means the attribute didn't exist, which is fine
    if ret != 0 && io::Error::last_os_error().raw_os_error() != Some(libc::ENOATTR) {
        warn!("Error removing security.capability from file");
    }
}

/// Clear suid/sgid bits from mode.
/// sgid is cleared only if group executable bit is set.
fn clear_suid_sgid(mode: u32) -> u32 {
    let mut new_mode = mode;

    // Clear suid bit
    new_mode &= !libc::S_ISUID as u32;

    // Clear sgid bit only if group executable bit is set
    if (mode & libc::S_IXGRP as u32) != 0 {
        new_mode &= !libc::S_ISGID as u32;
    }

    new_mode
}

/// Drops `count` references to `inode` and returns its data once the last one is gone, so the
/// caller can close its fds after unlocking the map.
fn forget_one(
    inodes: &mut MultikeyBTreeMap<Inode, InodeAltKey, Arc<InodeData>>,
    inode: Inode,
    count: u64,
) -> Option<Arc<InodeData>> {
    if let Some(data) = inodes.get(&inode) {
        // Acquiring the write lock on the inode map prevents new lookups from incrementing the
        // refcount but there is the possibility that a previous lookup already acquired a
        // reference to the inode data and is in the process of updating the refcount so we need
        // to loop here until we can decrement successfully.
        loop {
            let refcount = data.refcount.load(Ordering::Relaxed);

            // Saturating sub because it doesn't make sense for a refcount to go below zero and
            // we don't want misbehaving clients to cause integer overflow.
            let new_count = refcount.saturating_sub(count);

            // Synchronizes with the acquire load in `lookup`.
            if data
                .refcount
                .compare_exchange(refcount, new_count, Ordering::Release, Ordering::Relaxed)
                .unwrap()
                == refcount
            {
                if new_count == 0 {
                    // We just removed the last refcount for this inode. There's no need for an
                    // acquire fence here because we hold a write lock on the inode map and any
                    // thread that is waiting to do a forget on the same inode will have to wait
                    // until we release the lock. So there's is no other release store for us to
                    // synchronize with before deleting the entry.
                    return inodes.remove(&inode);
                }
                break;
            }
        }
    }
    None
}

impl FileSystem for PassthroughFs {
    type Inode = Inode;
    type Handle = Handle;

    fn init(&self, capable: FsOptions) -> io::Result<FsOptions> {
        let root = CString::new(self.cfg.root_dir.as_str()).expect("CString::new failed");

        // Safe because this doesn't modify any memory and we check the return value.
        // We use `O_PATH` because we just want this for traversing the directory tree
        // and not for actually reading the contents.
        let fd = unsafe {
            libc::openat(
                libc::AT_FDCWD,
                root.as_ptr(),
                libc::O_NOFOLLOW | libc::O_CLOEXEC,
            )
        };
        if fd < 0 {
            return Err(io::Error::last_os_error());
        }

        // Safe because we just opened this fd above.
        let f = unsafe { File::from_raw_fd(fd) };

        // Build a fake Context for fstat, it won't be using it anyways
        // as it'll be only looking at the host's bits.
        let ctx = Context {
            uid: 0,
            gid: 0,
            pid: 0,
        };
        let st = fstat(&ctx, self.cfg.semantics, f.as_raw_fd(), true)?;

        // Safe because this doesn't modify any memory and there is no need to check the return
        // value because this system call always succeeds. We need to clear the umask here because
        // we want the client to be able to set all the bits in the mode.
        unsafe { libc::umask(0o000) };

        let mut inodes = self.inodes.write().unwrap();

        // Not sure why the root inode gets a refcount of 2 but that's what libfuse does.
        inodes.insert(
            fuse::ROOT_ID,
            InodeAltKey {
                ino: st.st_ino,
                dev: st.st_dev,
            },
            Arc::new(InodeData {
                inode: fuse::ROOT_ID,
                ino: st.st_ino,
                dev: st.st_dev,
                refcount: AtomicU64::new(2),
                unlinked_fd: AtomicI64::new(-1),
                is_dir: true,
                read_only_file: Mutex::new(Weak::new()),
            }),
        );

        let mut opts = FsOptions::empty();
        if self.cfg.writeback && capable.contains(FsOptions::WRITEBACK_CACHE) {
            opts |= FsOptions::WRITEBACK_CACHE;
            self.writeback.store(true, Ordering::Relaxed);
        }

        if capable.contains(FsOptions::SUBMOUNTS) {
            opts |= FsOptions::SUBMOUNTS;
            self.announce_submounts.store(true, Ordering::Relaxed);
        }

        // Every lookup costs a round trip through the VMM, so let the kernel fetch a directory's
        // attributes along with its entries, and look up names in one directory concurrently.
        // Neither `readdirplus` nor `lookup` takes a lock on the directory.
        opts |= capable & (FsOptions::DO_READDIRPLUS | FsOptions::PARALLEL_DIROPS);
        // With READDIRPLUS_AUTO, Linux asks for attributes only in the first READDIR of a
        // directory and looks up the rest one name at a time. When the guest caches entries
        // anyway, fetching every name with its attributes saves those round trips.
        if !matches!(self.cfg.cache_policy, CachePolicy::Always) {
            opts |= capable & FsOptions::READDIRPLUS_AUTO;
        }

        Ok(opts)
    }

    fn destroy(&self) {
        self.handles.write().unwrap().clear();
        self.inodes.write().unwrap().clear();
    }

    fn statfs(&self, _ctx: Context, inode: Inode) -> io::Result<bindings::statvfs64> {
        let mut out = MaybeUninit::<bindings::statvfs64>::zeroed();

        let res = match self.inode_to_handle(inode, true)? {
            InodeHandle::Path(c_path) => unsafe {
                bindings::statvfs64(c_path.as_ptr(), out.as_mut_ptr())
            },
            InodeHandle::Fd(fd) => unsafe { bindings::fstatvfs64(fd, out.as_mut_ptr()) },
        };
        if res == 0 {
            // Safe because the kernel guarantees that `out` has been initialized.
            Ok(unsafe { out.assume_init() })
        } else {
            Err(linux_error(io::Error::last_os_error()))
        }
    }

    fn lookup(&self, ctx: Context, parent: Inode, name: &CStr) -> io::Result<Entry> {
        match self.do_lookup(ctx, parent, name, None) {
            // A notified guest hears of a host create (INVAL_ENTRY, or INC_EPOCH after lost
            // events), so it may cache that the name is missing.
            Err(e)
                if e.raw_os_error() == Some(libc::ENOENT)
                    && self.long_timeouts_safe.load(Ordering::Relaxed) =>
            {
                let mut entry = Entry::without_attributes();
                entry.entry_timeout = self.timeouts().1;
                Ok(entry)
            }
            result => result,
        }
    }

    fn forget(&self, _ctx: Context, inode: Inode, count: u64) {
        self.forget_inodes([(inode, count)]);
    }

    fn batch_forget(&self, _ctx: Context, requests: Vec<(Inode, u64)>) {
        self.forget_inodes(requests);
    }

    fn opendir(
        &self,
        ctx: Context,
        inode: Inode,
        flags: u32,
    ) -> io::Result<(Option<Handle>, OpenOptions)> {
        // Without OPENDIR the guest caches listings as with Always, and skips OPENDIR and
        // RELEASEDIR round trips from then on.
        if matches!(self.cfg.cache_policy, CachePolicy::Always) {
            return Err(enosys());
        }
        self.do_open(&ctx, inode, false, flags, true)
    }

    fn releasedir(
        &self,
        _ctx: Context,
        inode: Inode,
        _flags: u32,
        handle: Handle,
    ) -> io::Result<()> {
        self.do_release(inode, handle)
    }

    fn mkdir(
        &self,
        ctx: Context,
        parent: Inode,
        name: &CStr,
        mode: u32,
        umask: u32,
        extensions: Extensions,
    ) -> io::Result<Entry> {
        let c_path = self.name_to_path(parent, name)?;

        let (host_mode, complete) = match self.cfg.semantics {
            PermissionSemantics::LinuxComplete => (0o700, true),
            PermissionSemantics::LinuxSimplified => ((mode & !umask) as u16, false),
        };

        // Safe because this doesn't modify any memory and we check the return value.
        let res = unsafe { libc::mkdir(c_path.as_ptr(), host_mode) };
        if res == 0 {
            let ihandle = InodeHandle::Path(c_path);
            // Set security context
            if let Some(secctx) = extensions.secctx {
                set_secctx(&ihandle, secctx, false)?
            };

            if complete {
                set_stat(
                    &ctx,
                    self.cfg.semantics,
                    &ihandle,
                    None,
                    Some((ctx.uid, ctx.gid)),
                    Some(mode & !umask),
                )?;
            }
            self.do_lookup(ctx, parent, name, None)
        } else {
            Err(linux_error(io::Error::last_os_error()))
        }
    }

    fn rmdir(&self, ctx: Context, parent: Inode, name: &CStr) -> io::Result<()> {
        self.do_unlink(ctx, parent, name, libc::AT_REMOVEDIR)
    }

    fn readdir<F>(
        &self,
        _ctx: Context,
        inode: Inode,
        handle: Handle,
        size: u32,
        offset: u64,
        mut add_entry: F,
    ) -> io::Result<()>
    where
        F: FnMut(DirEntry) -> io::Result<usize>,
    {
        self.do_readdir(inode, handle, size, offset, false, |dir_entry, _| {
            add_entry(dir_entry)
        })
    }

    fn readdirplus<F>(
        &self,
        ctx: Context,
        inode: Inode,
        handle: Handle,
        size: u32,
        offset: u64,
        mut add_entry: F,
    ) -> io::Result<()>
    where
        F: FnMut(DirEntry, Entry) -> io::Result<usize>,
    {
        let before = self.host_events.load(Ordering::SeqCst);
        self.do_readdir(inode, handle, size, offset, true, |dir_entry, st| {
            // The directory stream keeps each name without a NUL, and without "." and "..".
            let name = CString::new(dir_entry.name).map_err(|_| einval())?;
            let entry = match self.do_lookup(ctx, inode, &name, st.map(|st| (st, before))) {
                Ok(entry) => entry,
                // A name removed since the directory was read still lists, without attributes,
                // instead of ending the reply early.
                Err(e) if e.raw_os_error() == Some(libc::ENOENT) => {
                    return add_entry(dir_entry, Entry::without_attributes());
                }
                Err(e) => return Err(e),
            };
            let looked_up = entry.inode;
            match add_entry(dir_entry, entry) {
                // The entry did not fit, so the kernel never saw the reference this lookup took.
                Ok(0) => {
                    self.forget_inodes([(looked_up, 1)]);
                    Ok(0)
                }
                Err(e) => {
                    self.forget_inodes([(looked_up, 1)]);
                    Err(e)
                }
                added => added,
            }
        })
    }

    fn read_downloads(&self, handle: Handle) -> bool {
        const SF_DATALESS: u32 = 0x4000_0000;
        let Some(data) = self.handles.read().unwrap().get(&handle).cloned() else {
            return false;
        };
        let fd = data.file.read().unwrap().as_raw_fd();
        fstat_flags(fd) & SF_DATALESS != 0
    }

    fn open(
        &self,
        ctx: Context,
        inode: Inode,
        kill_priv: bool,
        flags: u32,
    ) -> io::Result<(Option<Handle>, OpenOptions)> {
        self.do_open(&ctx, inode, kill_priv, flags, false)
    }

    fn release(
        &self,
        _ctx: Context,
        inode: Inode,
        _flags: u32,
        handle: Handle,
        _flush: bool,
        _flock_release: bool,
        _lock_owner: Option<u64>,
    ) -> io::Result<()> {
        self.do_release(inode, handle)
    }

    fn create(
        &self,
        ctx: Context,
        parent: Inode,
        name: &CStr,
        mode: u32,
        kill_priv: bool,
        flags: u32,
        umask: u32,
        extensions: Extensions,
    ) -> io::Result<(Entry, Option<Handle>, OpenOptions)> {
        let entry = self.host_entry(parent, name)?;

        let flags = self.parse_open_flags(flags as i32);
        let (host_mode, complete) = match self.cfg.semantics {
            PermissionSemantics::LinuxComplete => {
                let mode = if (flags & libc::O_DIRECTORY) != 0 {
                    0o700
                } else {
                    0o600
                };
                (mode, true)
            }
            PermissionSemantics::LinuxSimplified => (mode & !(umask & 0o777), false),
        };

        // Safe because this doesn't modify any memory and we check the return value. We don't
        // really check `flags` because if the kernel can't handle poorly specified flags then we
        // have much bigger problems.
        let fd = unsafe {
            libc::openat(
                entry.dirfd(),
                entry.path.as_ptr(),
                flags | libc::O_CREAT | libc::O_CLOEXEC | libc::O_NOFOLLOW,
                host_mode,
            )
        };
        if fd < 0 {
            return Err(linux_error(io::Error::last_os_error()));
        }
        let ihandle = InodeHandle::Fd(fd);

        let file_mode = libc::S_IFREG as u32 | (mode & !(umask & 0o777));
        if complete {
            if let Err(e) = set_stat(
                &ctx,
                self.cfg.semantics,
                &ihandle,
                None,
                Some((ctx.uid, ctx.gid)),
                Some(file_mode),
            ) {
                unsafe { libc::close(fd) };
                return Err(e);
            }
        }

        // Set security context
        if let Some(secctx) = extensions.secctx {
            set_secctx(&ihandle, secctx, false)?
        };

        // If O_TRUNC and kill_priv (OPEN_KILL_SUIDGID), clear security.capability.
        // We don't need to clear suid/sgid here because we've just updated them
        // unconditionally above.
        if (flags & libc::O_TRUNC) != 0 && kill_priv {
            remove_security_capability(&ihandle);
        }

        // Safe because we just opened this fd.
        let file = Arc::new(RwLock::new(unsafe { File::from_raw_fd(fd) }));

        // The file is open and its owner and mode are known, so its attributes need no walk of the
        // host path and no xattr read.
        let mut st = istat(&ctx, self.cfg.semantics, &ihandle, complete)?;
        if complete {
            st = stat_xattr_common(&mut st, Some(ctx.uid), Some(ctx.gid), Some(file_mode))?;
        }
        let entry = self.track_inode(st, st.st_dev);

        let handle = self.next_handle.fetch_add(1, Ordering::Relaxed);
        let data = HandleData {
            inode: entry.inode,
            file,
            dirstream: Mutex::new(DirStream::new()),
        };

        self.handles.write().unwrap().insert(handle, Arc::new(data));

        let mut opts = OpenOptions::empty();
        match self.cfg.cache_policy {
            CachePolicy::Never => opts |= OpenOptions::DIRECT_IO,
            CachePolicy::Always => opts |= OpenOptions::KEEP_CACHE,
            _ => {}
        };

        Ok((entry, Some(handle), opts))
    }

    fn unlink(&self, ctx: Context, parent: Inode, name: &CStr) -> io::Result<()> {
        self.do_unlink(ctx, parent, name, 0)
    }

    fn read<W: io::Write + ZeroCopyWriter>(
        &self,
        _ctx: Context,
        inode: Inode,
        handle: Handle,
        mut w: W,
        size: u32,
        offset: u64,
        _lock_owner: Option<u64>,
        _flags: u32,
    ) -> io::Result<usize> {
        debug!("read: {inode:?}");
        let data = self
            .handles
            .read()
            .unwrap()
            .get(&handle)
            .filter(|hd| hd.inode == inode)
            .cloned()
            .ok_or_else(ebadf)?;

        // This is safe because write_from uses preadv64, so the underlying file descriptor
        // offset is not affected by this operation.
        let f = data.file.read().unwrap();
        w.write_from(&f, size as usize, offset)
    }

    fn write<R: io::Read + ZeroCopyReader>(
        &self,
        ctx: Context,
        inode: Inode,
        handle: Handle,
        mut r: R,
        size: u32,
        offset: u64,
        _lock_owner: Option<u64>,
        delayed_write: bool,
        kill_priv: bool,
        flags: u32,
    ) -> io::Result<usize> {
        let data = self
            .handles
            .read()
            .unwrap()
            .get(&handle)
            .filter(|hd| hd.inode == inode)
            .cloned()
            .ok_or_else(ebadf)?;

        let f = data.file.read().unwrap();
        // macOS ignores `O_APPEND` for positioned writes, so the writeback of a shared
        // mapping lands at its offset like it should. The guest's own appends must land
        // after anything the host appended in the meantime, though, so send them through
        // `writev`, which `O_APPEND` does apply to.
        // With writeback caching the kernel handles `O_APPEND`.
        let writeback = self.writeback.load(Ordering::Relaxed);
        let result = if flags & bindings::LINUX_O_APPEND as u32 != 0 && !delayed_write && !writeback
        {
            r.append_to(&f, size as usize)
        } else {
            r.read_to(&f, size as usize, offset)
        };

        // If write succeeded and kill_priv is set, clear security.capability and suid/sgid
        if result.is_ok() && kill_priv {
            let fd = f.as_raw_fd();
            let ihandle = InodeHandle::Fd(fd);

            remove_security_capability(&ihandle);

            if let Ok(st) = fstat(&ctx, self.cfg.semantics, fd, false) {
                let new_mode = clear_suid_sgid(st.st_mode as u32);
                if new_mode != st.st_mode as u32 {
                    // Update mode in xattr
                    if let Err(err) = set_stat(
                        &ctx,
                        self.cfg.semantics,
                        &ihandle,
                        Some(st),
                        None,
                        Some(new_mode),
                    ) {
                        error!("Couldn't clear suid/sgid for inode {inode}: {err}");
                    }
                }
            }
        }

        result
    }

    fn getattr(
        &self,
        ctx: Context,
        inode: Inode,
        handle: Option<Handle>,
    ) -> io::Result<(bindings::stat64, Duration)> {
        self.do_getattr(&ctx, inode, handle)
    }

    fn setattr(
        &self,
        ctx: Context,
        inode: Inode,
        attr: bindings::stat64,
        handle: Option<Handle>,
        valid: SetattrValid,
    ) -> io::Result<(bindings::stat64, Duration)> {
        // If we have a handle then use it otherwise get a new fd from the inode.
        let ihandle = if let Some(handle) = handle.filter(|h| *h != 0) {
            let hd = self
                .handles
                .read()
                .unwrap()
                .get(&handle)
                .filter(|hd| hd.inode == inode)
                .cloned()
                .ok_or_else(ebadf)?;

            let fd = hd.file.write().unwrap().as_raw_fd();
            InodeHandle::Fd(fd)
        } else {
            self.inode_to_handle(inode, true)?
        };

        if valid.contains(SetattrValid::MODE) {
            set_stat(
                &ctx,
                self.cfg.semantics,
                &ihandle,
                None,
                None,
                Some(attr.st_mode as u32),
            )?
        }

        if valid.intersects(SetattrValid::UID | SetattrValid::GID) {
            let uid = if valid.contains(SetattrValid::UID) {
                attr.st_uid
            } else {
                // Cannot use -1 here because these are unsigned values.
                u32::MAX
            };
            let gid = if valid.contains(SetattrValid::GID) {
                attr.st_gid
            } else {
                // Cannot use -1 here because these are unsigned values.
                u32::MAX
            };

            remove_security_capability(&ihandle);
            let st = istat(&ctx, self.cfg.semantics, &ihandle, false)?;

            // Clear suid/sgid if UID or GID is being changed
            let new_mode = clear_suid_sgid(st.st_mode as u32);
            let new_mode = if new_mode != st.st_mode as u32 {
                Some(new_mode)
            } else {
                None
            };
            set_stat(
                &ctx,
                self.cfg.semantics,
                &ihandle,
                Some(st),
                Some((uid, gid)),
                new_mode,
            )?;
        }

        if valid.contains(SetattrValid::SIZE) {
            // Safe because this doesn't modify any memory and we check the return value.
            match ihandle {
                InodeHandle::Fd(fd) => {
                    let res = unsafe { libc::ftruncate(fd, attr.st_size) };
                    if res < 0 {
                        return Err(linux_error(io::Error::last_os_error()));
                    }

                    // Clear security.capability on truncate unconditionally
                    remove_security_capability(&ihandle);
                    let st = fstat(&ctx, self.cfg.semantics, fd, false)?;
                    let new_mode = clear_suid_sgid(st.st_mode as u32);
                    if new_mode != st.st_mode as u32 {
                        set_stat(
                            &ctx,
                            self.cfg.semantics,
                            &ihandle,
                            Some(st),
                            None,
                            Some(new_mode),
                        )?;
                    }
                }
                InodeHandle::Path(_) => {
                    // There is no `ftruncateat` so we need to get a new fd and truncate it.
                    let f = self.open_inode(inode, libc::O_NONBLOCK | libc::O_RDWR)?;
                    let res = unsafe { libc::ftruncate(f.as_raw_fd(), attr.st_size) };
                    if res < 0 {
                        return Err(linux_error(io::Error::last_os_error()));
                    }

                    // Clear security.capability on truncate unconditionally
                    //
                    // Do this here even if it means duplicating the code above to be able to
                    // reuse the FD we just opened, thus reducing the number of syscalls.
                    let ihandle = InodeHandle::Fd(f.as_raw_fd());
                    remove_security_capability(&ihandle);
                    let st = istat(&ctx, self.cfg.semantics, &ihandle, false)?;
                    let new_mode = clear_suid_sgid(st.st_mode as u32);
                    if new_mode != st.st_mode as u32 {
                        set_stat(
                            &ctx,
                            self.cfg.semantics,
                            &ihandle,
                            Some(st),
                            None,
                            Some(new_mode),
                        )?;
                    }
                }
            };
        }

        if valid.intersects(SetattrValid::ATIME | SetattrValid::MTIME) {
            let mut tvs = [
                libc::timespec {
                    tv_sec: 0,
                    tv_nsec: libc::UTIME_OMIT,
                },
                libc::timespec {
                    tv_sec: 0,
                    tv_nsec: libc::UTIME_OMIT,
                },
            ];

            if valid.contains(SetattrValid::ATIME_NOW) {
                tvs[0].tv_nsec = libc::UTIME_NOW;
            } else if valid.contains(SetattrValid::ATIME) {
                tvs[0].tv_sec = attr.st_atime;
                tvs[0].tv_nsec = attr.st_atime_nsec;
            }

            if valid.contains(SetattrValid::MTIME_NOW) {
                tvs[1].tv_nsec = libc::UTIME_NOW;
            } else if valid.contains(SetattrValid::MTIME) {
                tvs[1].tv_sec = attr.st_mtime;
                tvs[1].tv_nsec = attr.st_mtime_nsec;
            }

            // Safe because this doesn't modify any memory and we check the return value.
            let res = match ihandle {
                InodeHandle::Fd(fd) => unsafe { libc::futimens(fd, tvs.as_ptr()) },
                InodeHandle::Path(ref c_path) => unsafe {
                    libc::utimensat(
                        libc::AT_FDCWD,
                        c_path.as_ptr(),
                        tvs.as_ptr(),
                        libc::AT_SYMLINK_NOFOLLOW,
                    )
                },
            };
            if res < 0 {
                let err = linux_error(io::Error::last_os_error());
                return Err(self.stale_if_unlinked(inode, err));
            }
        }

        self.do_getattr(&ctx, inode, handle)
    }

    fn rename(
        &self,
        ctx: Context,
        olddir: Inode,
        oldname: &CStr,
        newdir: Inode,
        newname: &CStr,
        flags: u32,
    ) -> io::Result<()> {
        let mut mflags: u32 = 0;
        if ((flags as i32) & bindings::LINUX_RENAME_NOREPLACE) != 0 {
            mflags |= libc::RENAME_EXCL;
        }
        if ((flags as i32) & bindings::LINUX_RENAME_EXCHANGE) != 0 {
            mflags |= libc::RENAME_SWAP;
        }

        if ((flags as i32) & bindings::LINUX_RENAME_WHITEOUT) != 0
            && ((flags as i32) & bindings::LINUX_RENAME_EXCHANGE) != 0
        {
            return Err(linux_error(io::Error::from_raw_os_error(libc::EINVAL)));
        }

        let old_cpath = self.name_to_path(olddir, oldname)?;
        let new_cpath = self.name_to_path(newdir, newname)?;

        // macOS addresses inodes by their volfs path ("/.vol/{dev}/{ino}"),
        // which only resolves while the inode still has a directory entry. A
        // rename that REPLACES an existing target drops that target's last
        // link, so any inode the guest still holds open there would afterwards
        // resolve to a dangling volfs path and fail path-based ops
        // (getattr/open/setattr/...) with ENOENT (e.g. apt/dpkg's atomic
        // rewrite of /var/lib/dpkg/status, surfaced as
        // "close (2: No such file or directory)"). `do_unlink` already guards
        // the unlink case by stashing an fd to the doomed inode in
        // `InodeData.unlinked_fd`; mirror that for the overwritten target. Grab
        // it *before* the rename, while its entry still exists. RENAME_SWAP
        // keeps both inodes linked and RENAME_EXCL never overwrites, so skip
        // those; best-effort otherwise (a non-overwriting rename finds nothing).
        let doomed_fd = if (flags as i32)
            & (bindings::LINUX_RENAME_EXCHANGE | bindings::LINUX_RENAME_NOREPLACE)
            == 0
        {
            self.keep_unlinked(libc::AT_FDCWD, &new_cpath)
        } else {
            None
        };

        let res = unsafe { libc::renamex_np(old_cpath.as_ptr(), new_cpath.as_ptr(), mflags) };
        if res == 0 {
            // If the rename overwrote a tracked inode, hand its preserved fd to
            // the inode store so later ops resolve by fd, not the vanished path.
            // `store_unlinked_fd` takes ownership only when that inode is
            // tracked; close the fd ourselves otherwise so it is never leaked.
            if let Some(fd) = doomed_fd {
                match self.store_unlinked_fd(&ctx, fd) {
                    Ok(true) => {}
                    Ok(false) | Err(_) => unsafe {
                        libc::close(fd);
                    },
                }
            }

            if ((flags as i32) & bindings::LINUX_RENAME_WHITEOUT) != 0 {
                let (host_mode, complete) = match self.cfg.semantics {
                    PermissionSemantics::LinuxComplete => (0o600, true),
                    PermissionSemantics::LinuxSimplified => {
                        (((libc::S_IFCHR | 0o600) as u32), false)
                    }
                };
                let fd = unsafe {
                    libc::open(
                        old_cpath.as_ptr(),
                        libc::O_CREAT | libc::O_CLOEXEC | libc::O_NOFOLLOW,
                        host_mode,
                    )
                };
                if fd > 0 {
                    if complete {
                        if let Err(e) = set_stat(
                            &ctx,
                            self.cfg.semantics,
                            &InodeHandle::Fd(fd),
                            None,
                            None,
                            Some((libc::S_IFCHR | 0o600) as u32),
                        ) {
                            unsafe { libc::close(fd) };
                            return Err(e);
                        }
                    }

                    unsafe { libc::close(fd) };
                }
            }

            Ok(())
        } else {
            if let Some(fd) = doomed_fd {
                // The rename failed; nothing was overwritten. Drop the fd.
                unsafe { libc::close(fd) };
            }
            Err(linux_error(io::Error::last_os_error()))
        }
    }

    fn mknod(
        &self,
        ctx: Context,
        parent: Inode,
        name: &CStr,
        mode: u32,
        rdev: u32,
        umask: u32,
        extensions: Extensions,
    ) -> io::Result<Entry> {
        match self.cfg.semantics {
            PermissionSemantics::LinuxComplete => {
                self.mknod_complete(ctx, parent, name, mode, rdev, umask, extensions)
            }
            PermissionSemantics::LinuxSimplified => {
                self.mknod_simplified(ctx, parent, name, mode, rdev, umask, extensions)
            }
        }
    }

    fn link(
        &self,
        ctx: Context,
        inode: Inode,
        newparent: Inode,
        newname: &CStr,
    ) -> io::Result<Entry> {
        let orig_c_path = match self.inode_to_handle(inode, false)? {
            InodeHandle::Path(c_path) => c_path,
            InodeHandle::Fd(_) => return Err(ebadf()),
        };
        let link_c_path = self.name_to_path(newparent, newname)?;

        // Safe because this doesn't modify any memory and we check the return value.
        let res = unsafe { libc::link(orig_c_path.as_ptr(), link_c_path.as_ptr()) };
        if res == 0 {
            self.do_lookup(ctx, newparent, newname, None)
        } else {
            Err(linux_error(io::Error::last_os_error()))
        }
    }

    fn symlink(
        &self,
        ctx: Context,
        linkname: &CStr,
        parent: Inode,
        name: &CStr,
        extensions: Extensions,
    ) -> io::Result<Entry> {
        let c_path = self.name_to_path(parent, name)?;

        // Safe because this doesn't modify any memory and we check the return value.
        let res = unsafe { libc::symlink(linkname.as_ptr(), c_path.as_ptr()) };
        if res == 0 {
            let ihandle = InodeHandle::Path(c_path);

            // Set security context
            if let Some(secctx) = extensions.secctx {
                set_secctx(&ihandle, secctx, true)?
            };

            let mut entry = self.do_lookup(ctx, parent, name, None)?;
            if matches!(self.cfg.semantics, PermissionSemantics::LinuxComplete) {
                let mode = libc::S_IFLNK | 0o777;
                set_stat(
                    &ctx,
                    self.cfg.semantics,
                    &ihandle,
                    None,
                    Some((ctx.uid, ctx.gid)),
                    Some(mode as u32),
                )?;
                entry.attr.st_uid = ctx.uid;
                entry.attr.st_gid = ctx.gid;
                entry.attr.st_mode = mode;
            }
            Ok(entry)
        } else {
            Err(linux_error(io::Error::last_os_error()))
        }
    }

    fn readlink(&self, _ctx: Context, inode: Inode) -> io::Result<Vec<u8>> {
        let mut buf = vec![0; libc::PATH_MAX as usize];

        let res = match self.inode_to_handle(inode, true)? {
            InodeHandle::Path(c_path) => unsafe {
                libc::readlink(
                    c_path.as_ptr(),
                    buf.as_mut_ptr() as *mut libc::c_char,
                    buf.len(),
                )
            },
            InodeHandle::Fd(fd) => unsafe {
                libc::freadlink(fd, buf.as_mut_ptr() as *mut libc::c_char, buf.len()) as isize
            },
        };
        if res < 0 {
            return Err(linux_error(io::Error::last_os_error()));
        }

        buf.resize(res as usize, 0);
        Ok(buf)
    }

    fn flush(
        &self,
        _ctx: Context,
        inode: Inode,
        handle: Handle,
        _lock_owner: u64,
    ) -> io::Result<()> {
        let data = self
            .handles
            .read()
            .unwrap()
            .get(&handle)
            .filter(|hd| hd.inode == inode)
            .cloned()
            .ok_or_else(ebadf)?;

        // Since this method is called whenever an fd is closed in the client, we can emulate that
        // behavior by doing the same thing (dup-ing the fd and then immediately closing it). Safe
        // because this doesn't modify any memory and we check the return values.
        unsafe {
            let newfd = libc::dup(data.file.write().unwrap().as_raw_fd());
            if newfd < 0 {
                return Err(linux_error(io::Error::last_os_error()));
            }

            if libc::close(newfd) < 0 {
                Err(linux_error(io::Error::last_os_error()))
            } else {
                Ok(())
            }
        }
    }

    fn fsync(
        &self,
        _ctx: Context,
        inode: Inode,
        _datasync: bool,
        handle: Handle,
    ) -> io::Result<()> {
        let data = self
            .handles
            .read()
            .unwrap()
            .get(&handle)
            .filter(|hd| hd.inode == inode)
            .cloned()
            .ok_or_else(ebadf)?;

        let fd = data.file.write().unwrap().as_raw_fd();

        // Safe because this doesn't modify any memory and we check the return value.
        let res = unsafe { libc::fsync(fd) };

        if res == 0 {
            Ok(())
        } else {
            Err(linux_error(io::Error::last_os_error()))
        }
    }

    fn fsyncdir(
        &self,
        ctx: Context,
        inode: Inode,
        datasync: bool,
        handle: Handle,
    ) -> io::Result<()> {
        if handle == 0 {
            let dir = self.open_inode(inode, libc::O_RDONLY)?;
            return match unsafe { libc::fsync(dir.as_raw_fd()) } {
                0 => Ok(()),
                _ => Err(linux_error(io::Error::last_os_error())),
            };
        }
        self.fsync(ctx, inode, datasync, handle)
    }

    fn access(&self, ctx: Context, inode: Inode, mask: u32) -> io::Result<()> {
        let st = match self.inode_to_handle(inode, true)? {
            InodeHandle::Path(c_path) => lstat(&ctx, self.cfg.semantics, &c_path, false)?,
            InodeHandle::Fd(fd) => fstat(&ctx, self.cfg.semantics, fd, false)?,
        };

        let mode = mask as i32 & (libc::R_OK | libc::W_OK | libc::X_OK);

        if mode == libc::F_OK {
            // The file exists since we were able to call `stat(2)` on it.
            return Ok(());
        }

        // We use ctx.uid/ctx.gid for these checks, but when idmapped mounts
        // support is enabled on the guest side, it means that "default_permissions"
        // flag is set on virtiofs mount and FUSE_ACCESS request should never be
        // sent to the userspace. Please, refer to the kernel commit
        // ("fs/fuse: warn if fuse_access is called when idmapped mounts are allowed").
        // In case when idmapped mounts are not enabled we are good to rely on ctx.uid/ctx.gid values.

        if (mode & libc::R_OK) != 0
            && ctx.uid != 0
            && (st.st_uid != ctx.uid || st.st_mode & 0o400 == 0)
            && (st.st_gid != ctx.gid || st.st_mode & 0o040 == 0)
            && st.st_mode & 0o004 == 0
        {
            return Err(linux_error(io::Error::from_raw_os_error(libc::EACCES)));
        }

        if (mode & libc::W_OK) != 0
            && ctx.uid != 0
            && (st.st_uid != ctx.uid || st.st_mode & 0o200 == 0)
            && (st.st_gid != ctx.gid || st.st_mode & 0o020 == 0)
            && st.st_mode & 0o002 == 0
        {
            return Err(linux_error(io::Error::from_raw_os_error(libc::EACCES)));
        }

        // root can only execute something if it is executable by one of the owner, the group, or
        // everyone.
        if (mode & libc::X_OK) != 0
            && (ctx.uid != 0 || st.st_mode & 0o111 == 0)
            && (st.st_uid != ctx.uid || st.st_mode & 0o100 == 0)
            && (st.st_gid != ctx.gid || st.st_mode & 0o010 == 0)
            && st.st_mode & 0o001 == 0
        {
            return Err(linux_error(io::Error::from_raw_os_error(libc::EACCES)));
        }

        Ok(())
    }

    fn setxattr(
        &self,
        _ctx: Context,
        inode: Inode,
        name: &CStr,
        value: &[u8],
        flags: u32,
    ) -> io::Result<()> {
        debug!("setxattr: inode={inode} name={name:?} value={value:?}");

        if !self.cfg.xattr {
            return Err(linux_error(io::Error::from_raw_os_error(libc::ENOSYS)));
        }

        if name.to_bytes() == XATTR_KEY {
            return Err(linux_error(io::Error::from_raw_os_error(libc::EACCES)));
        }

        if name.to_bytes().starts_with(MACOS_XATTR_PREFIX) {
            return Err(linux_error(io::Error::from_raw_os_error(libc::EOPNOTSUPP)));
        }

        // macOS would keep a POSIX ACL as an inert xattr, without the mode it sets:
        // refusing it makes the guest set the mode with chmod(2) instead.
        if name.to_bytes().starts_with(b"system.posix_acl_") {
            return Err(linux_error(io::Error::from_raw_os_error(libc::EOPNOTSUPP)));
        }

        let mut mflags: i32 = 0;
        if (flags as i32) & bindings::LINUX_XATTR_CREATE != 0 {
            mflags |= libc::XATTR_CREATE;
        }
        if (flags as i32) & bindings::LINUX_XATTR_REPLACE != 0 {
            mflags |= libc::XATTR_REPLACE;
        }

        // Safe because this doesn't modify any memory and we check the return value.
        let res = match self.inode_to_handle(inode, true)? {
            InodeHandle::Path(c_path) => unsafe {
                libc::setxattr(
                    c_path.as_ptr(),
                    name.as_ptr(),
                    value.as_ptr() as *const libc::c_void,
                    value.len(),
                    0,
                    mflags as libc::c_int,
                )
            },
            InodeHandle::Fd(fd) => unsafe {
                libc::fsetxattr(
                    fd,
                    name.as_ptr(),
                    value.as_ptr() as *const libc::c_void,
                    value.len(),
                    0,
                    mflags as libc::c_int,
                )
            },
        };

        if res == 0 {
            Ok(())
        } else {
            Err(linux_error(io::Error::last_os_error()))
        }
    }

    fn getxattr(
        &self,
        _ctx: Context,
        inode: Inode,
        name: &CStr,
        size: u32,
    ) -> io::Result<GetxattrReply> {
        debug!("getxattr: inode={inode} name={name:?}, size={size}");

        if !self.cfg.xattr {
            return Err(linux_error(io::Error::from_raw_os_error(libc::ENOSYS)));
        }

        if name.to_bytes() == XATTR_KEY {
            return Err(linux_error(io::Error::from_raw_os_error(libc::EACCES)));
        }

        if name.to_bytes().starts_with(MACOS_XATTR_PREFIX) {
            return Err(linux_error(io::Error::from_raw_os_error(libc::ENODATA)));
        }

        let mut buf = vec![0; size as usize];

        let ihandle = self.inode_to_handle(inode, true)?;
        if lacks_xattr(&ihandle, name) {
            return Err(linux_error(io::Error::from_raw_os_error(libc::ENODATA)));
        }

        // Safe because this will only modify the contents of `buf`
        let res = match ihandle {
            InodeHandle::Path(c_path) => unsafe {
                if size == 0 {
                    libc::getxattr(
                        c_path.as_ptr(),
                        name.as_ptr(),
                        std::ptr::null_mut(),
                        size as libc::size_t,
                        0,
                        0,
                    )
                } else {
                    libc::getxattr(
                        c_path.as_ptr(),
                        name.as_ptr(),
                        buf.as_mut_ptr() as *mut libc::c_void,
                        size as libc::size_t,
                        0,
                        0,
                    )
                }
            },
            InodeHandle::Fd(fd) => unsafe {
                if size == 0 {
                    libc::fgetxattr(
                        fd,
                        name.as_ptr(),
                        std::ptr::null_mut(),
                        size as libc::size_t,
                        0,
                        0,
                    )
                } else {
                    libc::fgetxattr(
                        fd,
                        name.as_ptr(),
                        buf.as_mut_ptr() as *mut libc::c_void,
                        size as libc::size_t,
                        0,
                        0,
                    )
                }
            },
        };
        if res < 0 {
            return Err(linux_error(io::Error::last_os_error()));
        }

        if size == 0 {
            Ok(GetxattrReply::Count(res as u32))
        } else {
            buf.resize(res as usize, 0);
            Ok(GetxattrReply::Value(buf))
        }
    }

    fn listxattr(&self, _ctx: Context, inode: Inode, size: u32) -> io::Result<ListxattrReply> {
        if !self.cfg.xattr {
            return Err(linux_error(io::Error::from_raw_os_error(libc::ENOSYS)));
        }

        let mut buf = vec![0; 512_usize];

        // Safe because this will only modify the contents of `buf`.
        let res = match self.inode_to_handle(inode, true)? {
            InodeHandle::Path(c_path) => unsafe {
                libc::listxattr(
                    c_path.as_ptr(),
                    buf.as_mut_ptr() as *mut libc::c_char,
                    512,
                    0,
                )
            },
            InodeHandle::Fd(fd) => unsafe {
                libc::flistxattr(fd, buf.as_mut_ptr() as *mut libc::c_char, 512, 0)
            },
        };
        if res < 0 {
            return Err(linux_error(io::Error::last_os_error()));
        }

        buf.truncate(res as usize);

        if size == 0 {
            let mut clean_size = res as usize;

            for attr in buf.split(|c| *c == 0) {
                if attr.starts_with(&XATTR_KEY[..XATTR_KEY.len() - 1]) {
                    clean_size -= XATTR_KEY.len();
                } else if attr.starts_with(MACOS_XATTR_PREFIX) {
                    // attr does not include the null terminator; add 1 for it.
                    clean_size -= attr.len() + 1;
                }
            }

            Ok(ListxattrReply::Count(clean_size as u32))
        } else {
            let mut clean_buf = Vec::new();

            for attr in buf.split(|c| *c == 0) {
                if attr.is_empty()
                    || attr.starts_with(&XATTR_KEY[..XATTR_KEY.len() - 1])
                    || attr.starts_with(MACOS_XATTR_PREFIX)
                {
                    continue;
                }

                clean_buf.extend_from_slice(attr);
                clean_buf.push(0);
            }

            clean_buf.shrink_to_fit();

            if clean_buf.len() > size as usize {
                Err(io::Error::from_raw_os_error(LINUX_ERANGE))
            } else {
                Ok(ListxattrReply::Names(clean_buf))
            }
        }
    }

    fn removexattr(&self, _ctx: Context, inode: Inode, name: &CStr) -> io::Result<()> {
        if !self.cfg.xattr {
            return Err(linux_error(io::Error::from_raw_os_error(libc::ENOSYS)));
        }

        if name.to_bytes() == XATTR_KEY {
            return Err(linux_error(io::Error::from_raw_os_error(
                bindings::LINUX_EACCES,
            )));
        }

        if name.to_bytes().starts_with(MACOS_XATTR_PREFIX) {
            return Err(linux_error(io::Error::from_raw_os_error(libc::ENODATA)));
        }

        // Safe because this doesn't modify any memory and we check the return value.
        let res = match self.inode_to_handle(inode, true)? {
            InodeHandle::Path(c_path) => unsafe {
                libc::removexattr(c_path.as_ptr(), name.as_ptr(), 0)
            },
            InodeHandle::Fd(fd) => unsafe { libc::fremovexattr(fd, name.as_ptr(), 0) },
        };
        if res == 0 {
            Ok(())
        } else {
            Err(linux_error(io::Error::last_os_error()))
        }
    }

    fn fallocate(
        &self,
        ctx: Context,
        inode: Inode,
        handle: Handle,
        mode: u32,
        offset: u64,
        length: u64,
    ) -> io::Result<()> {
        let data = self
            .handles
            .read()
            .unwrap()
            .get(&handle)
            .filter(|hd| hd.inode == inode)
            .cloned()
            .ok_or_else(ebadf)?;

        let fd = data.file.write().unwrap().as_raw_fd();

        const SUPPORTED_FLAGS: i32 = bindings::LINUX_FALLOC_FL_ALLOCATE_RANGE
            | bindings::LINUX_FALLOC_FL_KEEP_SIZE
            | bindings::LINUX_FALLOC_FL_PUNCH_HOLE;

        if mode as i32 & !SUPPORTED_FLAGS != 0 {
            return Err(linux_error(io::Error::from_raw_os_error(libc::EOPNOTSUPP)));
        }

        let keep_size = mode & bindings::LINUX_FALLOC_FL_KEEP_SIZE as u32 != 0;
        let mode = mode & !bindings::LINUX_FALLOC_FL_KEEP_SIZE as u32;

        match mode as i32 {
            bindings::LINUX_FALLOC_FL_ALLOCATE_RANGE => {
                // The closest thing we have on macOS to posix_fallocate is F_PREALLOCATE,
                // but this one doesn't allow us to allocate arbitrary ranges, only allocate
                // blocks to the file's end.
                //
                // The best thing we can do here is extend the file to (offset + length).
                // This doesn't adhere to the same semantics, but should work fine (albeit
                // less performant) for most guest applications.
                let st = fstat(&ctx, self.cfg.semantics, fd, true)?;
                let new_length = (offset + length) as i64;

                if keep_size {
                    // Check the number of allocated blocks instead of the file size.
                    let disk_size = st.st_blocks * 512_i64;
                    if disk_size >= new_length {
                        return Ok(());
                    }
                    let mut fs = libc::fstore_t {
                        fst_flags: libc::F_ALLOCATEALL,
                        fst_posmode: libc::F_PEOFPOSMODE,
                        fst_offset: 0,
                        fst_length: new_length - disk_size,
                        fst_bytesalloc: 0,
                    };

                    let res = unsafe { libc::fcntl(fd, libc::F_PREALLOCATE, &mut fs as *mut _) };
                    if res < 0 {
                        return Err(linux_error(io::Error::last_os_error()));
                    }
                } else {
                    if st.st_size >= new_length {
                        return Ok(());
                    }
                    let res = unsafe { libc::ftruncate(fd, new_length) };
                    if res < 0 {
                        return Err(linux_error(io::Error::last_os_error()));
                    }
                }
            }
            bindings::LINUX_FALLOC_FL_PUNCH_HOLE => {
                if !keep_size {
                    // Linux forbids the use of PUNCH_HOLE without KEEP_SIZE.
                    return Err(linux_error(io::Error::from_raw_os_error(libc::EINVAL)));
                }

                let mut hole = libc::fpunchhole_t {
                    fp_offset: offset as i64,
                    fp_flags: 0,
                    reserved: 0,
                    fp_length: length as i64,
                };

                let res = unsafe { libc::fcntl(fd, libc::F_PUNCHHOLE, &mut hole as *mut _) };
                if res < 0 {
                    return Err(linux_error(io::Error::last_os_error()));
                }
            }
            _ => unreachable!(),
        }

        Ok(())
    }

    fn lseek(
        &self,
        _ctx: Context,
        inode: Inode,
        handle: Handle,
        offset: u64,
        whence: u32,
    ) -> io::Result<u64> {
        let data = self
            .handles
            .read()
            .unwrap()
            .get(&handle)
            .filter(|hd| hd.inode == inode)
            .cloned()
            .ok_or_else(ebadf)?;

        // SEEK_DATA and SEEK_HOLE have slightly different semantics
        // in Linux vs. macOS, which means we can't support them.
        let mwhence = if whence == 3 {
            // SEEK_DATA
            return Ok(offset);
        } else if whence == 4 {
            // SEEK_HOLE
            libc::SEEK_END
        } else {
            whence as i32
        };

        let fd = data.file.write().unwrap().as_raw_fd();

        // Safe because this doesn't modify any memory and we check the return value.
        let res = unsafe { libc::lseek(fd, offset as bindings::off64_t, mwhence as libc::c_int) };
        if res < 0 {
            Err(linux_error(io::Error::last_os_error()))
        } else {
            Ok(res as u64)
        }
    }

    fn setupmapping(
        &self,
        _ctx: Context,
        inode: Inode,
        _handle: Handle,
        foffset: u64,
        len: u64,
        flags: u64,
        moffset: u64,
        guest_shm_base: u64,
        shm_size: u64,
        map_sender: &Option<Sender<WorkerMessage>>,
    ) -> io::Result<()> {
        if map_sender.is_none() {
            return Err(linux_error(io::Error::from_raw_os_error(libc::ENOSYS)));
        }

        let open_flags = if (flags & fuse::SetupmappingFlags::WRITE.bits()) != 0 {
            libc::O_RDWR
        } else {
            libc::O_RDONLY
        };

        let prot_flags = if (flags & fuse::SetupmappingFlags::WRITE.bits()) != 0 {
            libc::PROT_READ | libc::PROT_WRITE
        } else {
            libc::PROT_READ
        };

        if (moffset + len) > shm_size {
            return Err(linux_error(io::Error::from_raw_os_error(libc::EINVAL)));
        }

        let guest_addr = guest_shm_base + moffset;

        debug!("setupmapping: ino {inode:?} guest_addr={guest_addr:x} len={len}");

        let file = self.open_inode(inode, open_flags)?;
        let fd = file.as_raw_fd();

        let host_addr = unsafe {
            libc::mmap(
                null_mut(),
                len as usize,
                prot_flags,
                libc::MAP_SHARED,
                fd,
                foffset as libc::off_t,
            )
        };
        if host_addr == libc::MAP_FAILED {
            return Err(linux_error(io::Error::last_os_error()));
        }

        drop(file);

        // We've checked that map_sender is something above.
        let sender = map_sender.as_ref().unwrap();
        let (reply_sender, reply_receiver) = unbounded();
        sender
            .send(WorkerMessage::GpuAddMapping(
                reply_sender,
                host_addr as u64,
                guest_addr,
                len,
            ))
            .unwrap();
        if !reply_receiver.recv().unwrap() {
            error!("Error requesting HVF the addition of a DAX window");
            unsafe { libc::munmap(host_addr, len as usize) };
            return Err(linux_error(io::Error::from_raw_os_error(libc::EINVAL)));
        }

        self.map_windows
            .lock()
            .unwrap()
            .insert(guest_addr, host_addr as u64);

        Ok(())
    }

    fn removemapping(
        &self,
        _ctx: Context,
        requests: Vec<fuse::RemovemappingOne>,
        guest_shm_base: u64,
        shm_size: u64,
        map_sender: &Option<Sender<WorkerMessage>>,
    ) -> io::Result<()> {
        if map_sender.is_none() {
            return Err(linux_error(io::Error::from_raw_os_error(libc::ENOSYS)));
        }

        for req in requests {
            let guest_addr = guest_shm_base + req.moffset;
            if (req.moffset + req.len) > shm_size {
                return Err(linux_error(io::Error::from_raw_os_error(libc::EINVAL)));
            }
            let host_addr = match self.map_windows.lock().unwrap().remove(&guest_addr) {
                Some(a) => a,
                None => return Err(linux_error(io::Error::from_raw_os_error(libc::EINVAL))),
            };
            debug!(
                "removemapping: guest_addr={:x} len={:?}",
                guest_addr, req.len
            );

            let sender = map_sender.as_ref().unwrap();
            let (reply_sender, reply_receiver) = unbounded();
            sender
                .send(WorkerMessage::GpuRemoveMapping(
                    reply_sender,
                    guest_addr,
                    req.len,
                ))
                .unwrap();
            if !reply_receiver.recv().unwrap() {
                error!("Error requesting HVF the removal of a DAX window");
                return Err(linux_error(io::Error::from_raw_os_error(libc::EINVAL)));
            }

            let ret = unsafe { libc::munmap(host_addr as *mut libc::c_void, req.len as usize) };
            if ret == -1 {
                error!("Error unmapping DAX window");
                return Err(linux_error(io::Error::last_os_error()));
            }
        }

        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::virtio::fs::fuse;
    use std::fs;
    use std::path::PathBuf;

    const CTX: Context = Context {
        uid: 0,
        gid: 0,
        pid: 0,
    };
    const LINUX_ARM64_O_DIRECT: i32 = 1 << 16;

    fn always_cached_share(name: &str, files: &[&str]) -> PassthroughFs {
        let dir = std::env::temp_dir().join(format!("libkrun-{}-{name}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        for f in files {
            std::fs::write(dir.join(f), b"").unwrap();
        }
        let cfg = Config {
            root_dir: dir.to_str().unwrap().to_string(),
            cache_policy: CachePolicy::Always,
            ..Default::default()
        };
        let fs = PassthroughFs::new(cfg, Arc::new(InodeAllocator::new())).unwrap();
        fs.init(FsOptions::empty()).unwrap();
        fs
    }

    // One READDIR of the root without a handle: at most `per_call` names, and the offset to go on.
    fn read_without_handle(fs: &PassthroughFs, offset: u64, per_call: usize) -> (Vec<String>, u64) {
        let (mut names, mut next) = (Vec::new(), offset);
        fs.readdir(CTX, fuse::ROOT_ID, 0, 32768, offset, |e| {
            if names.len() == per_call {
                return Ok(0);
            }
            names.push(String::from_utf8_lossy(e.name).into_owned());
            next = e.offset;
            Ok(1)
        })
        .unwrap();
        (names, next)
    }

    // Reads the root listing without a handle from `offset` to its end, as the guest does.
    fn list_from(fs: &PassthroughFs, mut offset: u64, per_call: usize) -> Vec<String> {
        let mut names = Vec::new();
        loop {
            let (more, next) = read_without_handle(fs, offset, per_call);
            if more.is_empty() {
                names.sort();
                return names;
            }
            names.extend(more);
            offset = next;
        }
    }

    fn list_without_handle(fs: &PassthroughFs, per_call: usize) -> Vec<String> {
        list_from(fs, 0, per_call)
    }

    #[test]
    fn opendir_is_not_implemented_when_always_cached() {
        let fs = always_cached_share("opendir", &[]);
        let err = fs.opendir(CTX, fuse::ROOT_ID, 0).unwrap_err();
        assert_eq!(err.raw_os_error(), enosys().raw_os_error());
    }

    #[test]
    fn readdir_without_handle_lists_across_calls_and_drops_the_snapshot() {
        let fs = always_cached_share("readdir", &["a", "b", "c", "d", "e"]);
        assert_eq!(list_without_handle(&fs, 2), ["a", "b", "c", "d", "e"]);
        assert!(fs.dir_snapshots.lock().unwrap().is_empty());
    }

    #[test]
    fn a_listing_with_attributes_matches_readdir_and_lstat() {
        let names: Vec<String> = (0..600).map(|i| format!("file-{i}")).collect();
        let names: Vec<&str> = names.iter().map(String::as_str).collect();
        let fs = always_cached_share("bulk", &names);
        let root = Path::new(&fs.cfg.root_dir);
        std::fs::write(root.join("file-1"), vec![b'x'; 5000]).unwrap();
        std::fs::hard_link(root.join("file-1"), root.join("hard")).unwrap();
        std::os::unix::fs::symlink("file-1", root.join("link")).unwrap();
        std::fs::create_dir(root.join("dir")).unwrap();
        let _socket = UnixListener::bind(root.join("s")).unwrap();

        let dir = File::open(root).unwrap();
        assert!(is_apfs(dir.as_raw_fd()));
        let (mut bulk, mut plain) = (DirStream::new(), DirStream::new());
        let attributes = bulk.fill_with_attributes(dir.as_raw_fd()).unwrap();
        plain
            .fill_from_fd(File::open(root).unwrap().as_raw_fd())
            .unwrap();
        assert_eq!(bulk.entries.len(), 604);
        assert_eq!(bulk.content_id(), plain.content_id());

        assert!(attributes.len() > 50 && attributes.len() < 604);
        for (entry, st) in bulk.entries.iter().zip(attributes) {
            let name = String::from_utf8_lossy(&entry.name).into_owned();
            let Some(st) = st else {
                assert!(name == "dir" || name == "s", "{name}");
                continue;
            };
            let path = CString::new(root.join(&name).to_str().unwrap()).unwrap();
            let expected = lstat(&CTX, PermissionSemantics::LinuxComplete, &path, true).unwrap();
            assert_eq!(st, expected, "{name}");
        }
    }

    #[test]
    fn a_reader_of_one_page_can_come_back_for_entries_it_was_sent() {
        let fs = always_cached_share("small", &["a", "b", "c"]);
        let read = |offset| {
            let mut entries = Vec::new();
            fs.readdir(CTX, fuse::ROOT_ID, 0, 4096, offset, |e| {
                entries.push((e.name.to_vec(), e.offset));
                Ok(1)
            })
            .unwrap();
            entries
        };
        let sent = read(0);
        for (name, _) in &sent[..2] {
            let name = std::str::from_utf8(name).unwrap();
            std::fs::remove_file(Path::new(&fs.cfg.root_dir).join(name)).unwrap();
        }
        assert_eq!(read(sent[1].1), sent[2..]);
        assert!(read(sent[2].1).is_empty());
        assert!(fs.dir_snapshots.lock().unwrap().is_empty());
    }

    #[test]
    fn a_host_event_before_an_inode_is_known_makes_its_attributes_old() {
        let fs = always_cached_share("events", &["a"]);
        let path = Path::new(&fs.cfg.root_dir).join("a");
        let old = std::fs::metadata(&path).unwrap();
        let c_path = CString::new(path.to_str().unwrap()).unwrap();
        let st = lstat(&CTX, PermissionSemantics::LinuxComplete, &c_path, true).unwrap();
        std::fs::write(&path, b"longer").unwrap();

        let size = |known| {
            let entry = fs.do_lookup(CTX, fuse::ROOT_ID, c"a", known).unwrap();
            fs.forget(CTX, entry.inode, 1);
            entry.attr.st_size
        };
        assert_eq!(size(Some((st, 0))), old.len() as i64);
        fs.note_host_events();
        assert_eq!(size(Some((st, 0))), 6);
        assert_eq!(size(None), 6);
        assert_eq!(fs.inodes.read().unwrap().values().count(), 1);
    }

    #[test]
    fn readdir_without_handle_marks_the_last_entry() {
        let fs = always_cached_share("last", &["a", "b", "c"]);
        let (_, middle) = read_without_handle(&fs, 0, 2);
        assert_ne!(middle >> LISTING_SHIFT, LISTING_END);
        let (_, end) = read_without_handle(&fs, middle, 2);
        assert_eq!(end >> LISTING_SHIFT, LISTING_END);
        assert!(fs.dir_snapshots.lock().unwrap().is_empty());
        assert!(read_without_handle(&fs, end, 2).0.is_empty());
    }

    #[test]
    fn readdir_without_handle_keeps_a_listing_per_reader() {
        let fs = always_cached_share("readers", &["a", "b", "c", "d"]);
        let (mut first, offset) = read_without_handle(&fs, 0, 2);
        std::fs::write(Path::new(&fs.cfg.root_dir).join("e"), b"").unwrap();
        assert_eq!(list_without_handle(&fs, 3), ["a", "b", "c", "d", "e"]);
        first.extend(list_from(&fs, offset, 1));
        first.sort();
        assert_eq!(first, ["a", "b", "c", "d"]);
        assert!(fs.dir_snapshots.lock().unwrap().is_empty());
    }

    #[test]
    fn readdir_without_handle_repeats_the_offsets_of_an_unchanged_directory() {
        let fs = always_cached_share("offsets", &["a", "b", "c"]);
        let (_, stopped_at) = read_without_handle(&fs, 0, 2);
        assert_eq!(read_without_handle(&fs, 0, 2).1, stopped_at);
        assert_eq!(list_without_handle(&fs, 1), ["a", "b", "c"]);
        assert_eq!(read_without_handle(&fs, 0, 2).1, stopped_at);
        std::fs::write(Path::new(&fs.cfg.root_dir).join("d"), b"").unwrap();
        assert_ne!(read_without_handle(&fs, 0, 2).1, stopped_at);
    }

    #[test]
    fn readdir_without_handle_drops_listings_of_forgotten_and_old_readers() {
        let fs = always_cached_share("abandoned", &["a", "b"]);
        std::fs::create_dir(Path::new(&fs.cfg.root_dir).join("d")).unwrap();
        std::fs::write(Path::new(&fs.cfg.root_dir).join("d/f"), b"").unwrap();
        let d = fs.lookup(CTX, fuse::ROOT_ID, c"d").unwrap().inode;
        fs.readdir(CTX, d, 0, 4096, 0, |_| Ok(0)).unwrap();
        assert_eq!(fs.dir_snapshots.lock().unwrap().len(), 1);
        fs.forget(CTX, d, 1);
        assert!(fs.dir_snapshots.lock().unwrap().is_empty());

        for i in 0..MAX_LISTINGS + 10 {
            std::fs::write(Path::new(&fs.cfg.root_dir).join(format!("n{i}")), b"").unwrap();
            read_without_handle(&fs, 0, 1);
        }
        assert_eq!(fs.dir_snapshots.lock().unwrap().len(), MAX_LISTINGS);
    }

    #[test]
    fn readdir_without_handle_sees_new_files_from_offset_zero() {
        let fs = always_cached_share("rewind", &["a"]);
        assert_eq!(list_without_handle(&fs, 10), ["a"]);
        std::fs::write(Path::new(&fs.cfg.root_dir).join("b"), b"").unwrap();
        assert_eq!(list_without_handle(&fs, 10), ["a", "b"]);
    }

    #[test]
    fn open_options_tell_files_from_directories() {
        for (policy, file, directory) in [
            (
                CachePolicy::Never,
                OpenOptions::DIRECT_IO,
                OpenOptions::empty(),
            ),
            (
                CachePolicy::Auto,
                OpenOptions::empty(),
                OpenOptions::empty(),
            ),
        ] {
            assert_eq!(open_options(&policy, false, false), file, "{policy:?} file");
            assert_eq!(
                open_options(&policy, true, true),
                directory,
                "{policy:?} directory"
            );
        }
    }

    #[test]
    fn open_options_skip_flush_only_for_read_only_files() {
        for policy in [CachePolicy::Never, CachePolicy::Auto, CachePolicy::Always] {
            assert!(open_options(&policy, false, true).contains(OpenOptions::NOFLUSH));
            assert!(!open_options(&policy, false, false).contains(OpenOptions::NOFLUSH));
            assert!(!open_options(&policy, true, true).contains(OpenOptions::NOFLUSH));
        }
    }

    #[test]
    fn replaced_directory_is_stale_not_missing() {
        let dir = std::env::temp_dir().join(format!("libkrun-{}-stale", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(dir.join("d")).unwrap();
        let cfg = Config {
            root_dir: dir.to_str().unwrap().to_string(),
            ..Default::default()
        };
        let fs = PassthroughFs::new(cfg, Arc::new(InodeAllocator::new())).unwrap();
        fs.init(FsOptions::empty()).unwrap();
        let name = |n: &str| CString::new(n).unwrap();

        let d = fs.lookup(CTX, fuse::ROOT_ID, &name("d")).unwrap().inode;
        std::fs::remove_dir(dir.join("d")).unwrap();
        std::fs::create_dir(dir.join("d")).unwrap();

        let errno = |r: io::Result<()>| r.unwrap_err().raw_os_error();
        let stale = estale().raw_os_error();
        assert_eq!(errno(fs.getattr(CTX, d, None).map(|_| ())), stale);
        assert_eq!(errno(fs.lookup(CTX, d, &name("x")).map(|_| ())), stale);
        assert_eq!(
            errno(fs.lookup(CTX, fuse::ROOT_ID, &name("x")).map(|_| ())),
            Some(libc::ENOENT)
        );
        assert!(fs.lookup(CTX, fuse::ROOT_ID, &name("d")).unwrap().inode != d);

        std::fs::remove_dir_all(&dir).unwrap();
    }
    fn share(name: &str) -> (PassthroughFs, std::path::PathBuf) {
        let dir = std::env::temp_dir().join(format!("libkrun-{}-{name}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        let cfg = Config {
            root_dir: dir.to_str().unwrap().to_string(),
            ..Default::default()
        };
        let fs = PassthroughFs::new(cfg, Arc::new(InodeAllocator::new())).unwrap();
        fs.init(FsOptions::empty()).unwrap();
        (fs, dir)
    }

    fn open_handle_fd(fs: &PassthroughFs, inode: Inode, flags: i32) -> io::Result<RawFd> {
        let (handle, _) = fs.open(CTX, inode, false, flags as u32)?;
        let data = fs.handles.read().unwrap()[&handle.unwrap()].clone();
        let fd = data.file.read().unwrap().as_raw_fd();
        Ok(fd)
    }

    fn create(fs: &PassthroughFs, parent: Inode, name: &CStr) -> io::Result<Inode> {
        let flags = (bindings::LINUX_O_CREAT | bindings::LINUX_O_EXCL) as u32;
        fs.create(
            CTX,
            parent,
            name,
            0o644,
            false,
            flags,
            0,
            Extensions::default(),
        )
        .map(|(entry, _, _)| entry.inode)
    }

    #[test]
    fn cached_directory_fd_follows_a_host_rename_and_ends_with_the_inode() {
        let (fs, dir) = share("dir-fd-cache");
        std::fs::create_dir(dir.join("d")).unwrap();
        let d = fs.lookup(CTX, fuse::ROOT_ID, c"d").unwrap().inode;
        create(&fs, d, c"a").unwrap();
        assert_eq!(fs.dir_fds.lock().unwrap().len(), 1);

        std::fs::rename(dir.join("d"), dir.join("e")).unwrap();
        create(&fs, d, c"b").unwrap();
        fs.unlink(CTX, d, c"a").unwrap();
        assert!(dir.join("e/b").exists() && !dir.join("e/a").exists());

        fs.unlink(CTX, d, c"b").unwrap();
        std::fs::remove_dir(dir.join("e")).unwrap();
        assert_eq!(
            create(&fs, d, c"c").unwrap_err().raw_os_error(),
            Some(libc::ENOENT)
        );
        fs.forget(CTX, d, 1);
        assert!(fs.dir_fds.lock().unwrap().is_empty());
        std::fs::remove_dir_all(&dir).unwrap();
    }

    #[test]
    fn directory_fd_cache_is_bounded() {
        let (fs, dir) = share("dir-fd-bound");
        for i in 0..DIR_FD_CACHE + 3 {
            let name = CString::new(format!("d{i}")).unwrap();
            std::fs::create_dir(dir.join(name.to_str().unwrap())).unwrap();
            let d = fs.lookup(CTX, fuse::ROOT_ID, &name).unwrap().inode;
            create(&fs, d, c"f").unwrap();
        }
        assert_eq!(fs.dir_fds.lock().unwrap().len(), DIR_FD_CACHE);
        std::fs::remove_dir_all(&dir).unwrap();
    }

    #[test]
    fn read_only_opens_reuse_a_cached_fd_until_forget() {
        let (fs, dir) = share("ro-fd-cache");
        std::fs::write(dir.join("f"), b"x").unwrap();
        let entry = fs.lookup(CTX, fuse::ROOT_ID, c"f").unwrap();

        open_handle_fd(&fs, entry.inode, libc::O_RDONLY).unwrap();
        assert!(fs.ro_fds.lock().unwrap().fds.contains_key(&entry.inode));
        open_handle_fd(&fs, entry.inode, libc::O_RDWR).unwrap();
        assert_eq!(fs.ro_fds.lock().unwrap().fds.len(), 1);

        fs.forget(CTX, entry.inode, 1);
        assert!(fs.ro_fds.lock().unwrap().fds.is_empty());
    }

    #[test]
    fn read_only_open_of_a_file_replaced_on_the_host_fails() {
        let (fs, dir) = share("ro-fd-replaced");
        std::fs::write(dir.join("f"), b"old").unwrap();
        let entry = fs.lookup(CTX, fuse::ROOT_ID, c"f").unwrap();
        open_handle_fd(&fs, entry.inode, libc::O_RDONLY).unwrap();

        std::fs::write(dir.join("new"), b"new").unwrap();
        std::fs::rename(dir.join("new"), dir.join("f")).unwrap();

        assert!(open_handle_fd(&fs, entry.inode, libc::O_RDONLY).is_err());
        assert!(fs.ro_fds.lock().unwrap().fds.is_empty());
    }

    #[test]
    fn ro_fd_cache_still_hits_when_more_files_than_fit_are_read_in_turn() {
        let mut cache = RoFdCache::new(80);
        let mut hits = 0;
        for inode in (0..100).cycle().take(1000) {
            hits += usize::from(cache.fds.contains_key(&inode));
            cache.insert(inode, File::open("/dev/null").unwrap());
            assert!(cache.fds.len() <= 80 && cache.fds.contains_key(&inode));
        }
        assert!(hits > 300, "{hits} hits");
    }

    #[test]
    fn ro_fd_cache_leaves_three_quarters_of_the_fd_limit() {
        let capacity = ro_fd_cache_capacity();
        let mut lim = libc::rlimit {
            rlim_cur: 0,
            rlim_max: 0,
        };
        assert_eq!(unsafe { libc::getrlimit(libc::RLIMIT_NOFILE, &mut lim) }, 0);
        assert!(capacity > 0 && capacity <= RO_FD_CACHE_MAX);
        assert!(capacity as libc::rlim_t <= lim.rlim_cur / 4);
    }

    #[test]
    fn long_timeouts_need_a_notified_guest() {
        let dir = std::env::temp_dir();
        let cfg = Config {
            root_dir: dir.to_str().unwrap().to_string(),
            attr_timeout: Duration::from_secs(60),
            entry_timeout: Duration::from_secs(60),
            ..Default::default()
        };
        let fs = PassthroughFs::new(cfg, Arc::new(InodeAllocator::new())).unwrap();
        let long = (Duration::from_secs(60), Duration::from_secs(60));
        let capped = (UNNOTIFIED_TIMEOUT, UNNOTIFIED_TIMEOUT);
        assert_eq!(fs.timeouts(), capped);
        fs.set_notified(true);
        assert_eq!(fs.timeouts(), long);
        fs.set_notified(false);
        assert_eq!(fs.timeouts(), capped);
    }

    #[test]
    fn missing_names_are_cached_only_while_notified() {
        let (fs, dir) = share("negative");
        let errno = fs
            .lookup(CTX, fuse::ROOT_ID, c"x")
            .err()
            .unwrap()
            .raw_os_error();
        assert_eq!(errno, Some(libc::ENOENT));

        fs.set_notified(true);
        let entry = fs.lookup(CTX, fuse::ROOT_ID, c"x").unwrap();
        assert_eq!((entry.inode, entry.entry_timeout), (0, fs.timeouts().1));
        let flags = libc::O_WRONLY as u32;
        let (entry, ..) = fs
            .create(
                CTX,
                fuse::ROOT_ID,
                c"x",
                0o644,
                false,
                flags,
                0,
                Extensions::default(),
            )
            .unwrap();
        assert_ne!(entry.inode, 0);
        assert_ne!(fs.lookup(CTX, fuse::ROOT_ID, c"x").unwrap().inode, 0);
        std::fs::remove_dir_all(&dir).unwrap();
    }

    #[test]
    fn a_looked_up_inode_survives_lookups_and_forgets_of_other_threads() {
        let (fs, dir) = share("lookup-race");
        std::fs::write(dir.join("f"), b"").unwrap();
        std::thread::scope(|scope| {
            for _ in 0..4 {
                scope.spawn(|| {
                    for _ in 0..20_000 {
                        let inode = fs.lookup(CTX, fuse::ROOT_ID, c"f").unwrap().inode;
                        fs.getattr(CTX, inode, None).unwrap();
                        fs.forget(CTX, inode, 1);
                    }
                });
            }
        });
        std::fs::remove_dir_all(&dir).unwrap();
    }

    #[test]
    fn epoch_survivors_are_open_files_and_known_directories() {
        let (fs, dir) = share("survivors");
        std::fs::create_dir(dir.join("d")).unwrap();
        std::fs::write(dir.join("open"), b"").unwrap();
        std::fs::write(dir.join("closed"), b"").unwrap();
        let d = fs.lookup(CTX, fuse::ROOT_ID, c"d").unwrap().inode;
        let open = fs.lookup(CTX, fuse::ROOT_ID, c"open").unwrap().inode;
        fs.lookup(CTX, fuse::ROOT_ID, c"closed").unwrap();
        fs.open(CTX, open, false, libc::O_RDONLY as u32).unwrap();

        let want: BTreeMap<Inode, bool> = [(fuse::ROOT_ID, true), (d, true), (open, false)].into();
        assert_eq!(fs.epoch_survivors(), want);
        std::fs::remove_dir_all(&dir).unwrap();
    }

    #[test]
    fn open_file_replaced_on_the_host_keeps_its_attributes() {
        let (fs, dir) = share("held");
        std::fs::write(dir.join("f"), b"old!").unwrap();
        let f = fs.lookup(CTX, fuse::ROOT_ID, c"f").unwrap().inode;
        let handle = fs.open(CTX, f, false, libc::O_RDONLY as u32).unwrap().0;

        std::fs::write(dir.join("f.tmp"), b"new content").unwrap();
        std::fs::rename(dir.join("f.tmp"), dir.join("f")).unwrap();

        let size = |h| fs.getattr(CTX, f, h).map(|(st, _)| st.st_size);
        assert_eq!(size(handle).unwrap(), 4);
        assert_eq!(size(None).unwrap(), 4);
        fs.release(CTX, f, 0, handle.unwrap(), false, false, None)
            .unwrap();
        assert_eq!(
            size(None).unwrap_err().raw_os_error(),
            estale().raw_os_error()
        );

        std::fs::remove_dir_all(&dir).unwrap();
    }

    #[test]
    fn setattr_sets_times_without_following_symlinks() {
        let dir = std::env::temp_dir().join(format!("libkrun-{}-times", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        std::fs::write(dir.join("f"), b"x").unwrap();
        std::os::unix::fs::symlink("f", dir.join("l")).unwrap();
        let cfg = Config {
            root_dir: dir.to_str().unwrap().to_string(),
            ..Default::default()
        };
        let fs = PassthroughFs::new(cfg, Arc::new(InodeAllocator::new())).unwrap();
        fs.init(FsOptions::empty()).unwrap();

        let mut attr: bindings::stat64 = unsafe { std::mem::zeroed() };
        attr.st_mtime = 1_000_000_000;
        attr.st_mtime_nsec = 5;
        let link = fs.lookup(CTX, fuse::ROOT_ID, c"l").unwrap().inode;
        let (st, _) = fs
            .setattr(CTX, link, attr, None, SetattrValid::MTIME)
            .unwrap();
        assert_eq!((st.st_mtime, st.st_mtime_nsec), (1_000_000_000, 5));
        let target = std::fs::metadata(dir.join("f")).unwrap();
        assert_ne!(
            std::os::unix::fs::MetadataExt::mtime(&target),
            1_000_000_000
        );

        std::fs::remove_dir_all(&dir).unwrap();
    }

    #[test]
    fn setattr_times_of_a_removed_directory_is_stale() {
        let (fs, dir) = share("times-stale");
        std::fs::create_dir(dir.join("d")).unwrap();
        let d = fs.lookup(CTX, fuse::ROOT_ID, c"d").unwrap().inode;
        std::fs::remove_dir(dir.join("d")).unwrap();
        let attr: bindings::stat64 = unsafe { std::mem::zeroed() };
        let err = fs
            .setattr(CTX, d, attr, None, SetattrValid::MTIME)
            .err()
            .unwrap();
        assert_eq!(err.raw_os_error(), estale().raw_os_error());
        std::fs::remove_dir_all(&dir).unwrap();
    }

    #[test]
    fn lacks_xattr_tells_present_from_missing_names() {
        let path = std::env::temp_dir().join(format!("libkrun-{}-xattr", std::process::id()));
        std::fs::write(&path, b"x").unwrap();
        let c_path = CString::new(path.to_str().unwrap()).unwrap();
        let file = InodeHandle::Path(c_path.clone());
        let cap = CStr::from_bytes_with_nul(SECURITY_CAPABILITY).unwrap();
        assert!(lacks_xattr(&file, cap));

        let value = b"v";
        for name in [c"user.other", c"security.capability"] {
            let res = unsafe {
                libc::setxattr(
                    c_path.as_ptr(),
                    name.as_ptr(),
                    value.as_ptr() as *const _,
                    1,
                    0,
                    0,
                )
            };
            assert_eq!(res, 0);
        }
        assert!(!lacks_xattr(&file, cap));
        assert!(lacks_xattr(&file, c"security.capabilit"));
        remove_security_capability(&file);
        assert!(lacks_xattr(&file, cap));
        assert!(!lacks_xattr(&file, c"user.other"));

        std::fs::remove_file(&path).unwrap();
    }

    fn kept_fd(fs: &PassthroughFs, inode: Inode) -> i64 {
        fs.inodes
            .read()
            .unwrap()
            .get(&inode)
            .unwrap()
            .unlinked_fd
            .load(Ordering::Acquire)
    }

    #[test]
    fn unlink_keeps_only_files_the_guest_holds_open() {
        let (fs, dir) = share("unlink");
        std::fs::write(dir.join("open"), b"open").unwrap();
        std::fs::write(dir.join("closed"), b"closed").unwrap();
        let open = fs.lookup(CTX, fuse::ROOT_ID, c"open").unwrap().inode;
        let closed = fs.lookup(CTX, fuse::ROOT_ID, c"closed").unwrap().inode;
        fs.open(CTX, open, false, libc::O_RDONLY as u32).unwrap();

        fs.unlink(CTX, fuse::ROOT_ID, c"open").unwrap();
        fs.unlink(CTX, fuse::ROOT_ID, c"closed").unwrap();
        assert!(!dir.join("open").exists() && !dir.join("closed").exists());

        assert!(kept_fd(&fs, open) >= 0);
        assert_eq!(fs.getattr(CTX, open, None).unwrap().0.st_size, 4);
        assert_eq!(kept_fd(&fs, closed), -1);
        assert!(fs.getattr(CTX, closed, None).is_err());
        std::fs::remove_dir_all(&dir).unwrap();
    }

    #[test]
    fn unlink_of_a_hard_link_leaves_opens_of_the_other_name_alone() {
        let (fs, dir) = share("hardlink");
        std::fs::write(dir.join("a"), b"content").unwrap();
        std::fs::hard_link(dir.join("a"), dir.join("b")).unwrap();
        let a = fs.lookup(CTX, fuse::ROOT_ID, c"a").unwrap().inode;
        let b = fs.lookup(CTX, fuse::ROOT_ID, c"b").unwrap().inode;
        assert_eq!(a, b);
        fs.open(CTX, a, false, libc::O_RDONLY as u32).unwrap();

        fs.unlink(CTX, fuse::ROOT_ID, c"a").unwrap();
        assert_eq!(kept_fd(&fs, a), -1);
        let flags = (bindings::LINUX_O_TRUNC | libc::O_WRONLY) as u32;
        let (handle, _) = fs.open(CTX, b, false, flags).unwrap();
        assert_eq!(std::fs::metadata(dir.join("b")).unwrap().len(), 0);
        let fd = fs.handles.read().unwrap()[&handle.unwrap()]
            .file
            .read()
            .unwrap()
            .as_raw_fd();
        assert_eq!(
            unsafe { libc::write(fd, b"new".as_ptr() as *const _, 3) },
            3
        );
        assert_eq!(std::fs::read(dir.join("b")).unwrap(), b"new");
        std::fs::remove_dir_all(&dir).unwrap();
    }

    #[test]
    fn rename_over_an_open_file_keeps_it_usable() {
        let (fs, dir) = share("rename");
        std::fs::write(dir.join("target"), b"target").unwrap();
        std::fs::write(dir.join("new"), b"new").unwrap();
        let target = fs.lookup(CTX, fuse::ROOT_ID, c"target").unwrap().inode;
        let new = fs.lookup(CTX, fuse::ROOT_ID, c"new").unwrap().inode;
        fs.open(CTX, target, false, libc::O_RDONLY as u32).unwrap();

        fs.rename(CTX, fuse::ROOT_ID, c"new", fuse::ROOT_ID, c"target", 0)
            .unwrap();

        assert_eq!(fs.getattr(CTX, target, None).unwrap().0.st_size, 6);
        assert_eq!(fs.getattr(CTX, new, None).unwrap().0.st_size, 3);
        let refcount = fs
            .inodes
            .read()
            .unwrap()
            .get(&new)
            .unwrap()
            .refcount
            .load(Ordering::Relaxed);
        assert_eq!(refcount, 1);
        std::fs::remove_dir_all(&dir).unwrap();
    }

    fn override_of(path: &CString) -> (Option<u32>, Option<u32>, Option<u32>) {
        let mut st = MaybeUninit::<bindings::stat64>::zeroed();
        assert_eq!(unsafe { libc::lstat(path.as_ptr(), st.as_mut_ptr()) }, 0);
        get_xattr_lstat(path, unsafe { st.assume_init() }).unwrap()
    }

    #[test]
    fn test_override_xattr_read_only_when_the_file_has_it() {
        let path = std::env::temp_dir().join(format!("krun-xattr-{}", std::process::id()));
        File::create(&path).unwrap();
        let c_path = CString::new(path.to_str().unwrap()).unwrap();
        let set = |name: &[u8], value: &[u8]| {
            let res = unsafe {
                libc::setxattr(
                    c_path.as_ptr(),
                    name.as_ptr().cast(),
                    value.as_ptr().cast(),
                    value.len(),
                    0,
                    0,
                )
            };
            assert_eq!(res, 0);
        };

        assert_eq!(override_of(&c_path), (None, None, None));
        // Other names alone don't count.
        set(b"user.other\0", b"1");
        assert_eq!(override_of(&c_path), (None, None, None));
        set(XATTR_KEY, b"1000:1001:0644");
        assert_eq!(override_of(&c_path), (Some(1000), Some(1001), Some(0o644)));

        let fd = File::open(&path).unwrap();
        let mut st = MaybeUninit::<bindings::stat64>::zeroed();
        assert_eq!(unsafe { libc::fstat(fd.as_raw_fd(), st.as_mut_ptr()) }, 0);
        let st = unsafe { st.assume_init() };
        assert_eq!(
            get_xattr_fstat(fd.as_raw_fd(), st).unwrap(),
            (Some(1000), Some(1001), Some(0o644))
        );
        std::fs::remove_file(&path).unwrap();
    }

    #[test]
    fn test_has_override_xattr() {
        let list = |names: &'static [u8]| {
            move |buf: *mut libc::c_char, len: usize| {
                assert!(names.len() <= len);
                unsafe { std::ptr::copy_nonoverlapping(names.as_ptr(), buf.cast(), names.len()) };
                names.len() as isize
            }
        };
        assert!(!has_override_xattr(list(b"")));
        assert!(!has_override_xattr(list(b"com.apple.provenance\0")));
        assert!(!has_override_xattr(list(
            b"user.containers.override_stat.x\0"
        )));
        assert!(has_override_xattr(list(
            b"com.apple.provenance\0user.containers.override_stat\0"
        )));
        // A list that fails or doesn't fit sends the caller to ask directly.
        assert!(has_override_xattr(|_, _| -1));
    }

    struct Share {
        dir: PathBuf,
        fs: PassthroughFs,
    }

    impl Share {
        fn with_file(name: &str) -> Self {
            let dir = std::env::temp_dir()
                .join(format!("libkrun-passthrough-{}-{name}", std::process::id()));
            fs::create_dir_all(&dir).unwrap();
            fs::write(dir.join(name), b"contents").unwrap();
            let cfg = Config {
                root_dir: dir.to_str().unwrap().to_string(),
                ..Default::default()
            };
            let fs = PassthroughFs::new(cfg, Arc::new(InodeAllocator::new())).unwrap();
            fs.init(FsOptions::empty()).unwrap();
            Share { dir, fs }
        }

        fn inode(&self, name: &str) -> Inode {
            let name = CString::new(name).unwrap();
            self.fs.lookup(CTX, fuse::ROOT_ID, &name).unwrap().inode
        }

        fn open(&self, inode: Inode, flags: i32) -> Handle {
            self.fs
                .open(CTX, inode, false, flags as u32)
                .unwrap()
                .0
                .unwrap()
        }

        fn fd(&self, handle: Handle) -> RawFd {
            self.fs.handles.read().unwrap()[&handle]
                .file
                .read()
                .unwrap()
                .as_raw_fd()
        }
    }

    impl Drop for Share {
        fn drop(&mut self) {
            let _ = fs::remove_dir_all(&self.dir);
        }
    }

    #[test]
    fn read_only_handles_of_one_inode_share_a_host_file() {
        let share = Share::with_file("shared");
        let inode = share.inode("shared");

        let first = share.open(inode, libc::O_RDONLY);
        let second = share.open(inode, libc::O_RDONLY);

        assert_eq!(share.fd(first), share.fd(second));
    }

    #[test]
    fn read_only_handles_with_other_flags_share_the_host_file() {
        let share = Share::with_file("flags");
        let inode = share.inode("flags");

        let plain = share.open(inode, libc::O_RDONLY);
        for flags in [
            bindings::LINUX_O_NONBLOCK,
            bindings::LINUX_O_SYNC,
            LINUX_ARM64_O_DIRECT,
        ] {
            let handle = share.open(inode, libc::O_RDONLY | flags);
            assert_eq!(share.fd(plain), share.fd(handle), "flags {flags:#x}");
        }
    }

    #[test]
    fn a_writable_handle_gets_its_own_host_file() {
        let share = Share::with_file("writable");
        let inode = share.inode("writable");

        let reader = share.open(inode, libc::O_RDONLY);
        let writer = share.open(inode, libc::O_RDWR);

        assert_ne!(share.fd(reader), share.fd(writer));
    }

    #[test]
    fn directory_handles_keep_their_own_host_file() {
        let share = Share::with_file("dirs");

        let flags = libc::O_RDONLY as u32;
        let first = share
            .fs
            .opendir(CTX, fuse::ROOT_ID, flags)
            .unwrap()
            .0
            .unwrap();
        let second = share
            .fs
            .opendir(CTX, fuse::ROOT_ID, flags)
            .unwrap()
            .0
            .unwrap();

        assert_ne!(share.fd(first), share.fd(second));
    }

    #[test]
    fn the_shared_host_file_closes_with_the_last_handle() {
        let share = Share::with_file("released");
        let inode = share.inode("released");
        let first = share.open(inode, libc::O_RDONLY);
        let second = share.open(inode, libc::O_RDONLY);

        let shared = Arc::downgrade(&share.fs.handles.read().unwrap()[&first].file);

        share.fs.do_release(inode, first).unwrap();
        assert!(shared.upgrade().is_some());
        share.fs.do_release(inode, second).unwrap();

        assert!(shared.upgrade().is_none());
    }
}
