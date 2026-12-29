//! Lets short work in the guest run ahead of other busy programs on the Mac.
//!
//! A vCPU thread that wakes up on a busy Mac waits behind every running thread of the same priority. File system work
//! sleeps and wakes all the time, so it becomes several times slower. But a guest that computes on all vCPUs would leave
//! next to nothing for the Mac at a higher priority, so the vCPUs only have it while the VM uses few CPUs.

use std::os::unix::thread::JoinHandleExt;
use std::thread::{self, JoinHandle};
use std::time::{Duration, Instant};

const INTERVAL: Duration = Duration::from_millis(100);
const QOS_CLASS_USER_INITIATED: libc::c_uint = 0x19;

extern "C" {
    fn pthread_override_qos_class_start_np(
        thread: libc::pthread_t,
        class: libc::c_uint,
        relative_priority: libc::c_int,
    ) -> *mut libc::c_void;
    fn pthread_override_qos_class_end_np(qos_override: *mut libc::c_void) -> libc::c_int;
}

/// Smoothed CPU use of the VM, in CPUs.
#[derive(Default)]
struct Load(f64);

impl Load {
    /// Takes the CPUs used in the last interval and says whether the vCPUs may run ahead.
    fn update(&mut self, used: f64, limit: f64) -> bool {
        self.0 += (used - self.0) / 10.0;
        self.0 < limit
    }
}

fn cpu_time() -> Duration {
    // SAFETY: getrusage() only writes to `usage`, for which all zeroes is a valid value.
    let usage = unsafe {
        let mut usage: libc::rusage = std::mem::zeroed();
        libc::getrusage(libc::RUSAGE_SELF, &mut usage);
        usage
    };
    let time = |t: libc::timeval| Duration::new(t.tv_sec as u64, t.tv_usec as u32 * 1000);
    time(usage.ru_utime) + time(usage.ru_stime)
}

/// Starts the thread that raises and lowers the priority of `vcpus`, which must run as long as the process.
pub fn start<T>(vcpus: &[&JoinHandle<T>]) -> std::io::Result<()> {
    let threads: Vec<usize> = vcpus.iter().map(|v| v.as_pthread_t() as usize).collect();
    let limit = thread::available_parallelism().map_or(1.0, |n| n.get() as f64 / 3.0);
    thread::Builder::new()
        .name("vcpu boost".into())
        .spawn(move || {
            let mut load = Load::default();
            let mut overrides: Vec<usize> = Vec::new();
            let (mut then, mut cpu_then) = (Instant::now(), cpu_time());
            loop {
                let (now, cpu) = (Instant::now(), cpu_time());
                let elapsed = (now - then).as_secs_f64().max(0.001);
                let boost = load.update((cpu - cpu_then).as_secs_f64() / elapsed, limit);
                (then, cpu_then) = (now, cpu);
                if boost && overrides.is_empty() {
                    // SAFETY: the vCPU threads run as long as the process.
                    overrides.extend(threads.iter().map(|t| unsafe {
                        pthread_override_qos_class_start_np(*t as _, QOS_CLASS_USER_INITIATED, 0)
                            as usize
                    }));
                } else if !boost {
                    for o in overrides.drain(..).filter(|o| *o != 0) {
                        // SAFETY: `o` is an override started above and not ended yet.
                        unsafe { pthread_override_qos_class_end_np(o as _) };
                    }
                }
                thread::sleep(INTERVAL);
            }
        })
        .map(|_| ())
}

#[cfg(test)]
mod tests {
    use super::Load;

    #[test]
    fn runs_ahead_only_while_the_vm_uses_few_cpus() {
        let mut load = Load::default();
        assert!((0..50).all(|_| load.update(2.5, 4.0)));
        assert!(load.update(11.0, 4.0), "a short burst keeps it");
        assert!(!(0..5).all(|_| load.update(11.0, 4.0)));
        assert!((0..50).all(|_| !load.update(5.5, 4.0)));
        assert!((0..20).any(|_| load.update(0.1, 4.0)));
    }
}
