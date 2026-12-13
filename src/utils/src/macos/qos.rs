//! Lab experiment: QoS class for a host thread from an environment variable (ui, in, def, ut).

extern "C" {
    fn pthread_set_qos_class_self_np(qos_class: u32, relative_priority: i32) -> i32;
}

/// Sets the calling thread's QoS class from `var`; unset or unknown leaves it alone.
pub fn set_from_env(var: &str) {
    let class = match std::env::var(var).as_deref() {
        Ok("ui") => 0x21,
        Ok("in") => 0x19,
        Ok("def") => 0x15,
        Ok("ut") => 0x11,
        _ => return,
    };
    // SAFETY: plain libpthread call on the current thread.
    let ret = unsafe { pthread_set_qos_class_self_np(class, 0) };
    log::warn!("lab qos {var}={class:#x} -> {ret}");
}
