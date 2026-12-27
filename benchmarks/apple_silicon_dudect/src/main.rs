//! Native ARM64 Apple Silicon `dudect` + ARMv8.4 `DIT` + Mach-O CT audit harness
//! for Xiphos-768 U-12 deferred-check decapsulation.
//!
//! References:
//! - `ref/xiphos-zcash-prototype` commit `e990d6431d3440000370705faacd64a818bf05f7`
//! - `xiphos::SecretKey::decap` (`crates/xiphos/src/kem.rs`)
//! - `sym_decrypt_select` verbatim mirror of `crates/xiphos-zcash/src/deferred.rs:72-102`
//! - Broken control: `chacha20poly1305::ChaCha20Poly1305::decrypt_inout_detached`
//!   (same crate/version as `crates/xiphos-zcash/src/note_encryption.rs:45-49`)
//!
//! Note: `lto = false` and `#[inline(never)]` keep the exported C symbols intact
//! for `/usr/bin/objdump -d` disassembly inspection.

use std::hint::black_box;
use std::os::unix::process::ExitStatusExt;
use std::process::{Command, ExitCode};
use std::time::Instant;

use chacha20::ChaCha20;
use chacha20::cipher::{KeyIvInit, StreamCipher, StreamCipherSeek};
use chacha20poly1305::{AeadInOut, ChaCha20Poly1305, KeyInit as AeadKeyInit, Nonce};
use poly1305::Poly1305;
use poly1305::universal_hash::UniversalHash;
use serde::Serialize;
use subtle::{Choice, ConditionallySelectable, ConstantTimeEq};
use xiphos::params::{CT_SIZE, DIVERSIFIER_SIZE, SK_SIZE};
use xiphos::{ClosureOutput, SecretKey, unchecked};
use zeroize::Zeroizing;

/// Orchard/Ironwood note plaintext size (1 lead + 11 diversifier + 8 value + 32 rseed + 512 memo).
const NOTE_PLAINTEXT_SIZE: usize = 564;
/// Poly1305 authentication tag size.
const TAG_SIZE: usize = 16;
/// Number of pre-generated 4 KiB-aligned samples per class pool.
const POOL_SIZE: usize = 32;
/// Warmup iterations before each measurement run.
const WARMUP_ITERS: usize = 10_000;
/// Exact commit of `ref/xiphos-zcash-prototype` audited here.
const PROTO_COMMIT: &str = "e990d6431d3440000370705faacd64a818bf05f7";

/// 4 KiB-aligned input record containing one Xiphos-768 ciphertext and one inner
/// ChaCha20-Poly1305 ciphertext+tag pair. Padding avoids cross-record cache-line sharing.
#[repr(C, align(4096))]
#[derive(Clone)]
struct U12Input {
    ct_x: [u8; CT_SIZE],
    enc_ct: [u8; NOTE_PLAINTEXT_SIZE],
    tag: [u8; TAG_SIZE],
    key: [u8; 32],
}

// ---------------------------------------------------------------------------
// Exported C-ABI audit targets (disassembled with /usr/bin/objdump -d)
// ---------------------------------------------------------------------------

/// Verbatim mirror of `xiphos_zcash::deferred::sym_decrypt_select`
/// (`ref/xiphos-zcash-prototype/crates/xiphos-zcash/src/deferred.rs:72-102`).
///
/// Always computes Poly1305 tag, always applies ChaCha20 keystream to all `N` bytes,
/// and selects plaintext bytes branchlessly with `u8::conditional_select`.
#[inline(never)]
fn sym_decrypt_select<const N: usize>(
    key: &[u8; 32],
    ciphertext: &[u8; N],
    tag: &[u8; TAG_SIZE],
) -> (Choice, Zeroizing<[u8; N]>) {
    let mut cipher = ChaCha20::new(key.into(), &[0u8; 12].into());

    let mut mac_key = Zeroizing::new([0u8; 32]);
    cipher.apply_keystream(&mut mac_key[..]);
    let mut mac = Poly1305::new((&*mac_key).into());
    cipher.seek(64u64);

    mac.update_padded(ciphertext);
    let mut lengths = [0u8; 16];
    lengths[8..].copy_from_slice(&(N as u64).to_le_bytes());
    mac.update(&[lengths.into()]);
    let expected = mac.finalize();
    let ok = expected.as_slice().ct_eq(tag);

    let mut plaintext = Zeroizing::new(*ciphertext);
    cipher.apply_keystream(&mut plaintext[..]);
    for byte in plaintext.iter_mut() {
        *byte = u8::conditional_select(&0, byte, ok);
    }
    (ok, plaintext)
}

/// Standard branching ChaCha20-Poly1305 decryption (`chacha20poly1305` 0.11.0).
/// Verifies Poly1305 tag first and skips ChaCha20 decryption on invalid tag.
#[inline(never)]
fn sym_decrypt_branching<const N: usize>(
    key: &[u8; 32],
    ciphertext: &[u8; N],
    tag: &[u8; TAG_SIZE],
) -> (Choice, Zeroizing<[u8; N]>) {
    let mut buf = Zeroizing::new(*ciphertext);
    let res = ChaCha20Poly1305::new(key.into()).decrypt_inout_detached(
        &Nonce::default(),
        &[],
        buf.as_mut().into(),
        tag.into(),
    );
    if res.is_ok() {
        (Choice::from(1), buf)
    } else {
        buf.fill(0);
        (Choice::from(0), buf)
    }
}

/// Exported standalone symbol for `sym_decrypt_select::<564>` disassembly and timing.
#[unsafe(no_mangle)]
#[inline(never)]
pub extern "C" fn audit_sym_decrypt_select_564(
    key: *const [u8; 32],
    ciphertext: *const [u8; NOTE_PLAINTEXT_SIZE],
    tag: *const [u8; TAG_SIZE],
    out_first_byte: *mut u8,
) -> u8 {
    let (key, ciphertext, tag) = unsafe { (&*key, &*ciphertext, &*tag) };
    let (ok, pt) = sym_decrypt_select(key, ciphertext, tag);
    unsafe {
        *out_first_byte = pt[0];
    }
    ok.unwrap_u8()
}

/// Exported proper U-12 deferred-check decapsulation symbol:
/// `xiphos::SecretKey::decap` with `sym_decrypt_select::<564>` inside the closure.
///
/// NOTE: For minimal KEM+AEAD isolation, the closure passes `ss_x` directly as the
/// 32-byte ChaCha20-Poly1305 key (omitting classical Pallas ECDH and BLAKE2b KDF,
/// which are public-data / orthogonal to the U-12 FO-vs-AEAD constant-time boundary).
#[unsafe(no_mangle)]
#[inline(never)]
pub extern "C" fn audit_xiphos_decap_u12_proper(
    sk: *const SecretKey,
    ct_x: *const [u8; CT_SIZE],
    enc_ct: *const [u8; NOTE_PLAINTEXT_SIZE],
    tag: *const [u8; TAG_SIZE],
    out_first_byte: *mut u8,
) -> u8 {
    let (sk, ct_x, enc_ct, tag) = unsafe { (&*sk, &*ct_x, &*enc_ct, &*tag) };
    let ct_opt = sk.decap::<DIVERSIFIER_SIZE, Zeroizing<[u8; NOTE_PLAINTEXT_SIZE]>>(ct_x, |ss_x| {
        let (ok, pt) = sym_decrypt_select(ss_x, enc_ct, tag);
        let diversifier: [u8; DIVERSIFIER_SIZE] = pt[1..1 + DIVERSIFIER_SIZE]
            .try_into()
            .expect("11-byte diversifier");
        ClosureOutput {
            ok,
            diversifier,
            value: pt,
        }
    });
    let accepted = ct_opt.is_some().unwrap_u8();
    let val: Option<Zeroizing<[u8; NOTE_PLAINTEXT_SIZE]>> = ct_opt.into();
    let first = match val {
        Some(p) => p[0],
        None => 0,
    };
    unsafe {
        *out_first_byte = first;
    }
    accepted
}

/// Isolated U-12 proper symbol WITHOUT the caller-side `Option::from` 564-byte `memcpy`.
/// Drops `CtOption` directly so `honest` (accept=1) and `random` (accept=0) execute
/// the exact same post-`decap` teardown instructions.
#[unsafe(no_mangle)]
#[inline(never)]
pub extern "C" fn audit_xiphos_decap_u12_proper_no_memcpy(
    sk: *const SecretKey,
    ct_x: *const [u8; CT_SIZE],
    enc_ct: *const [u8; NOTE_PLAINTEXT_SIZE],
    tag: *const [u8; TAG_SIZE],
    out_first_byte: *mut u8,
) -> u8 {
    let (sk, ct_x, enc_ct, tag) = unsafe { (&*sk, &*ct_x, &*enc_ct, &*tag) };
    let mut pt_byte = 0u8;
    let ct_opt = sk.decap::<DIVERSIFIER_SIZE, Zeroizing<[u8; NOTE_PLAINTEXT_SIZE]>>(ct_x, |ss_x| {
        let (ok, pt) = sym_decrypt_select(ss_x, enc_ct, tag);
        pt_byte = pt[0];
        let diversifier: [u8; DIVERSIFIER_SIZE] = pt[1..1 + DIVERSIFIER_SIZE]
            .try_into()
            .expect("11-byte diversifier");
        ClosureOutput {
            ok,
            diversifier,
            value: pt,
        }
    });
    let accept = ct_opt.is_some();
    let released = u8::conditional_select(&0, &pt_byte, accept);
    drop(ct_opt);
    unsafe {
        *out_first_byte = released;
    }
    accept.unwrap_u8()
}

/// Exported broken U-12 control symbol:
/// `xiphos::SecretKey::decap` with branching `chacha20poly1305` (skips ChaCha20 on bad tag).
#[unsafe(no_mangle)]
#[inline(never)]
pub extern "C" fn audit_xiphos_decap_u12_broken(
    sk: *const SecretKey,
    ct_x: *const [u8; CT_SIZE],
    enc_ct: *const [u8; NOTE_PLAINTEXT_SIZE],
    tag: *const [u8; TAG_SIZE],
    out_first_byte: *mut u8,
) -> u8 {
    let (sk, ct_x, enc_ct, tag) = unsafe { (&*sk, &*ct_x, &*enc_ct, &*tag) };
    let ct_opt = sk.decap::<DIVERSIFIER_SIZE, Zeroizing<[u8; NOTE_PLAINTEXT_SIZE]>>(ct_x, |ss_x| {
        let (ok, pt) = sym_decrypt_branching(ss_x, enc_ct, tag);
        let diversifier: [u8; DIVERSIFIER_SIZE] = pt[1..1 + DIVERSIFIER_SIZE]
            .try_into()
            .expect("11-byte diversifier");
        ClosureOutput {
            ok,
            diversifier,
            value: pt,
        }
    });
    let accepted = ct_opt.is_some().unwrap_u8();
    let val: Option<Zeroizing<[u8; NOTE_PLAINTEXT_SIZE]>> = ct_opt.into();
    let first = match val {
        Some(p) => p[0],
        None => 0,
    };
    unsafe {
        *out_first_byte = first;
    }
    accepted
}

// ---------------------------------------------------------------------------
// High-resolution ARM64 timers + macOS QoS pinning
// ---------------------------------------------------------------------------

#[repr(C)]
struct MachTimebaseInfo {
    numer: u32,
    denom: u32,
}

unsafe extern "C" {
    fn mach_absolute_time() -> u64;
    fn mach_timebase_info(info: *mut MachTimebaseInfo) -> i32;
    fn pthread_set_qos_class_self_np(qos_class: u32, relative_priority: i32) -> i32;
}

const QOS_CLASS_USER_INTERACTIVE: u32 = 0x21;

fn set_high_qos() -> i32 {
    unsafe { pthread_set_qos_class_self_np(QOS_CLASS_USER_INTERACTIVE, 0) }
}

fn mach_timebase() -> (u32, u32) {
    let mut info = MachTimebaseInfo { numer: 0, denom: 0 };
    unsafe {
        mach_timebase_info(&mut info);
    }
    (info.numer, info.denom)
}

#[cfg(target_arch = "aarch64")]
#[inline(always)]
fn read_cntfrq() -> u64 {
    let freq: u64;
    unsafe {
        core::arch::asm!(
            "mrs {freq}, cntfrq_el0",
            freq = out(reg) freq,
            options(nomem, nostack, preserves_flags),
        );
    }
    freq
}

#[cfg(target_arch = "aarch64")]
#[inline(always)]
fn read_cntvct() -> u64 {
    let cnt: u64;
    unsafe {
        core::arch::asm!(
            "isb",
            "mrs {cnt}, cntvct_el0",
            cnt = out(reg) cnt,
            options(nomem, nostack, preserves_flags),
        );
    }
    cnt
}

#[cfg(target_arch = "aarch64")]
#[inline(always)]
fn read_cntvct_end() -> u64 {
    let cnt: u64;
    unsafe {
        core::arch::asm!(
            "isb",
            "mrs {cnt}, cntvct_el0",
            "isb",
            cnt = out(reg) cnt,
            options(nomem, nostack, preserves_flags),
        );
    }
    cnt
}

// ---------------------------------------------------------------------------
// ARMv8.4 DIT (Data Independent Timing) safe read/write
// ---------------------------------------------------------------------------

#[cfg(target_arch = "aarch64")]
#[inline(never)]
fn read_dit() -> u64 {
    let val: u64;
    unsafe {
        // S3_3_C4_C2_5 is the architectural encoding of PSTATE.DIT (bit 24).
        core::arch::asm!(
            "mrs {val}, S3_3_C4_C2_5",
            val = out(reg) val,
            options(nomem, nostack, preserves_flags),
        );
    }
    val
}

#[cfg(target_arch = "aarch64")]
#[inline(never)]
fn write_dit(enable: bool) {
    let val: u64 = if enable { 1u64 << 24 } else { 0u64 };
    unsafe {
        core::arch::asm!(
            "msr S3_3_C4_C2_5, {val}",
            "isb",
            val = in(reg) val,
            options(nomem, nostack, preserves_flags),
        );
    }
}

#[derive(Serialize, Clone, Debug)]
struct DitProbeResult {
    permitted: bool,
    exit_code: Option<i32>,
    signal: Option<i32>,
    dit_before_hex: Option<String>,
    dit_after_set_hex: Option<String>,
    dit_after_clear_hex: Option<String>,
    dit_bit_was_set_after_enable: bool,
    dit_bit_was_cleared_after_disable: bool,
    raw_output: String,
}

fn run_dit_probe_self() -> ExitCode {
    let before = read_dit();
    write_dit(true);
    let after_set = read_dit();
    write_dit(false);
    let after_clear = read_dit();
    println!("0x{before:016x} 0x{after_set:016x} 0x{after_clear:016x}");
    ExitCode::SUCCESS
}

fn probe_dit_in_child() -> DitProbeResult {
    let exe = std::env::current_exe().expect("current_exe");
    let out = Command::new(exe)
        .arg("probe-dit")
        .output()
        .expect("spawn probe-dit child");
    let raw = String::from_utf8_lossy(&out.stdout).trim().to_string();
    let signal = out.status.signal();
    let exit_code = out.status.code();
    if out.status.success() {
        let parts: Vec<&str> = raw.split_whitespace().collect();
        if parts.len() == 3 {
            let parse = |s: &str| u64::from_str_radix(s.trim_start_matches("0x"), 16).ok();
            let after_set = parse(parts[1]).unwrap_or(0);
            let after_clear = parse(parts[2]).unwrap_or(0);
            return DitProbeResult {
                permitted: true,
                exit_code,
                signal,
                dit_before_hex: Some(parts[0].to_string()),
                dit_after_set_hex: Some(parts[1].to_string()),
                dit_after_clear_hex: Some(parts[2].to_string()),
                dit_bit_was_set_after_enable: (after_set & (1u64 << 24)) != 0,
                dit_bit_was_cleared_after_disable: (after_clear & (1u64 << 24)) == 0,
                raw_output: raw,
            };
        }
    }
    DitProbeResult {
        permitted: false,
        exit_code,
        signal,
        dit_before_hex: None,
        dit_after_set_hex: None,
        dit_after_clear_hex: None,
        dit_bit_was_set_after_enable: false,
        dit_bit_was_cleared_after_disable: false,
        raw_output: format!(
            "stdout={raw:?} stderr={:?}",
            String::from_utf8_lossy(&out.stderr).trim()
        ),
    }
}

// ---------------------------------------------------------------------------
// Deterministic SplitMix64 / Xoshiro256** PRNG (no external rand dep needed)
// ---------------------------------------------------------------------------

struct Rng {
    state: u64,
}

impl Rng {
    fn new(seed: u64) -> Self {
        Self { state: seed }
    }
    #[inline(always)]
    fn next_u64(&mut self) -> u64 {
        self.state = self.state.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.state;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }
    fn fill_bytes(&mut self, buf: &mut [u8]) {
        for chunk in buf.chunks_mut(8) {
            let v = self.next_u64().to_le_bytes();
            let n = chunk.len();
            chunk.copy_from_slice(&v[..n]);
        }
    }
}

fn sym_encrypt(key: &[u8; 32], buf: &mut [u8]) -> [u8; TAG_SIZE] {
    ChaCha20Poly1305::new(key.into())
        .encrypt_inout_detached(&Nonce::default(), &[], buf.into())
        .expect("plaintext fits")
        .into()
}

// ---------------------------------------------------------------------------
// Welch's t-test & dudect percentile analysis
// ---------------------------------------------------------------------------

#[derive(Serialize, Clone, Debug)]
struct WelchStats {
    n0: usize,
    n1: usize,
    mean0_ticks: f64,
    mean1_ticks: f64,
    diff_ticks: f64,
    diff_ns: f64,
    std0_ticks: f64,
    std1_ticks: f64,
    t_value: f64,
    abs_t: f64,
}

#[derive(Serialize, Clone, Debug)]
struct PercentileCut {
    label: String,
    cutoff_percentile: f64,
    cutoff_ticks: u64,
    stats: WelchStats,
}

#[derive(Serialize, Clone, Debug)]
struct ExperimentResult {
    name: String,
    description: String,
    dit_enabled: bool,
    total_traces: usize,
    wall_time_ms: f64,
    ticks_per_sec: u64,
    ns_per_tick: f64,
    accepted_count_class0: u64,
    accepted_count_class1: u64,
    min_ticks: u64,
    p50_ticks: u64,
    p95_ticks: u64,
    p99_ticks: u64,
    p999_ticks: u64,
    p9999_ticks: u64,
    max_ticks: u64,
    full: WelchStats,
    trimmed_cuts: Vec<PercentileCut>,
    dudect_curve_max_abs_t: f64,
    dudect_curve_max_at_percentile: f64,
    dudect_curve_max_cutoff_ticks: u64,
    dudect_curve_max_diff_ns: f64,
    verdict_4_5: String,
    verdict_10: String,
}

fn welch_from_slices(a: &[u64], b: &[u64], ns_per_tick: f64) -> WelchStats {
    let n0 = a.len();
    let n1 = b.len();
    let (mut m0, mut s0) = (0.0f64, 0.0f64);
    for (i, &x) in a.iter().enumerate() {
        let xf = x as f64;
        let k = (i + 1) as f64;
        let delta = xf - m0;
        m0 += delta / k;
        s0 += delta * (xf - m0);
    }
    let (mut m1, mut s1) = (0.0f64, 0.0f64);
    for (i, &x) in b.iter().enumerate() {
        let xf = x as f64;
        let k = (i + 1) as f64;
        let delta = xf - m1;
        m1 += delta / k;
        s1 += delta * (xf - m1);
    }
    let var0 = if n0 > 1 { s0 / (n0 - 1) as f64 } else { 0.0 };
    let var1 = if n1 > 1 { s1 / (n1 - 1) as f64 } else { 0.0 };
    let denom = (var0 / n0 as f64 + var1 / n1 as f64).sqrt();
    let t = if denom > 0.0 {
        (m0 - m1) / denom
    } else {
        0.0
    };
    let diff = m0 - m1;
    WelchStats {
        n0,
        n1,
        mean0_ticks: m0,
        mean1_ticks: m1,
        diff_ticks: diff,
        diff_ns: diff * ns_per_tick,
        std0_ticks: var0.sqrt(),
        std1_ticks: var1.sqrt(),
        t_value: t,
        abs_t: t.abs(),
    }
}

fn welch_capped(a: &[u64], b: &[u64], cap: u64, ns_per_tick: f64) -> WelchStats {
    let mut n0 = 0usize;
    let mut m0 = 0.0f64;
    let mut s0 = 0.0f64;
    for &x in a {
        if x <= cap {
            n0 += 1;
            let xf = x as f64;
            let delta = xf - m0;
            m0 += delta / n0 as f64;
            s0 += delta * (xf - m0);
        }
    }
    let mut n1 = 0usize;
    let mut m1 = 0.0f64;
    let mut s1 = 0.0f64;
    for &x in b {
        if x <= cap {
            n1 += 1;
            let xf = x as f64;
            let delta = xf - m1;
            m1 += delta / n1 as f64;
            s1 += delta * (xf - m1);
        }
    }
    let var0 = if n0 > 1 { s0 / (n0 - 1) as f64 } else { 0.0 };
    let var1 = if n1 > 1 { s1 / (n1 - 1) as f64 } else { 0.0 };
    let denom = if n0 > 1 && n1 > 1 {
        (var0 / n0 as f64 + var1 / n1 as f64).sqrt()
    } else {
        0.0
    };
    let t = if denom > 0.0 {
        (m0 - m1) / denom
    } else {
        0.0
    };
    let diff = m0 - m1;
    WelchStats {
        n0,
        n1,
        mean0_ticks: m0,
        mean1_ticks: m1,
        diff_ticks: diff,
        diff_ns: diff * ns_per_tick,
        std0_ticks: var0.sqrt(),
        std1_ticks: var1.sqrt(),
        t_value: t,
        abs_t: t.abs(),
    }
}

fn analyze(
    name: &str,
    description: &str,
    dit_enabled: bool,
    c0: Vec<u64>,
    c1: Vec<u64>,
    accepted0: u64,
    accepted1: u64,
    wall_time_ms: f64,
    ticks_per_sec: u64,
) -> ExperimentResult {
    let ns_per_tick = 1_000_000_000.0 / ticks_per_sec as f64;
    let total = c0.len() + c1.len();

    let mut all = Vec::with_capacity(total);
    all.extend_from_slice(&c0);
    all.extend_from_slice(&c1);
    all.sort_unstable();

    let pct = |p: f64| -> u64 {
        let idx = ((all.len() - 1) as f64 * p).round() as usize;
        all[idx.min(all.len() - 1)]
    };

    let full = welch_from_slices(&c0, &c1, ns_per_tick);

    let named_cuts = [
        ("p50", 0.50),
        ("p90", 0.90),
        ("p95", 0.95),
        ("p99", 0.99),
        ("p99.9", 0.999),
        ("p99.99", 0.9999),
    ];
    let mut trimmed_cuts = Vec::with_capacity(named_cuts.len());
    for (label, p) in named_cuts {
        let cap = pct(p);
        let stats = welch_capped(&c0, &c1, cap, ns_per_tick);
        trimmed_cuts.push(PercentileCut {
            label: label.to_string(),
            cutoff_percentile: p * 100.0,
            cutoff_ticks: cap,
            stats,
        });
    }

    // Classic dudect 100-percentile cropping curve: p_i = 1 - 0.5^(10 * i / 100) for i=1..=100
    let mut max_abs_t = full.abs_t;
    let mut max_pct = 100.0f64;
    let mut max_cap = *all.last().unwrap_or(&0);
    let mut max_diff_ns = full.diff_ns;

    let mut prev_cap = u64::MAX;
    for i in 1..=100 {
        let p = 1.0 - 0.5f64.powf(10.0 * (i as f64) / 100.0);
        let cap = pct(p);
        if cap == prev_cap {
            continue;
        }
        prev_cap = cap;
        let st = welch_capped(&c0, &c1, cap, ns_per_tick);
        if st.n0 >= 1000 && st.n1 >= 1000 && st.abs_t > max_abs_t {
            max_abs_t = st.abs_t;
            max_pct = p * 100.0;
            max_cap = cap;
            max_diff_ns = st.diff_ns;
        }
    }
    for cut in &trimmed_cuts {
        if cut.stats.n0 >= 1000 && cut.stats.n1 >= 1000 && cut.stats.abs_t > max_abs_t {
            max_abs_t = cut.stats.abs_t;
            max_pct = cut.cutoff_percentile;
            max_cap = cut.cutoff_ticks;
            max_diff_ns = cut.stats.diff_ns;
        }
    }

    let verdict_4_5 = if max_abs_t > 4.5 {
        "FAIL_LEAK_DETECTED".to_string()
    } else {
        "PASS_NO_LEAK_DETECTED".to_string()
    };
    let verdict_10 = if max_abs_t > 10.0 {
        "FAIL_STRONG_LEAK".to_string()
    } else {
        "PASS".to_string()
    };

    ExperimentResult {
        name: name.to_string(),
        description: description.to_string(),
        dit_enabled,
        total_traces: total,
        wall_time_ms,
        ticks_per_sec,
        ns_per_tick,
        accepted_count_class0: accepted0,
        accepted_count_class1: accepted1,
        min_ticks: all[0],
        p50_ticks: pct(0.50),
        p95_ticks: pct(0.95),
        p99_ticks: pct(0.99),
        p999_ticks: pct(0.999),
        p9999_ticks: pct(0.9999),
        max_ticks: *all.last().unwrap_or(&0),
        full,
        trimmed_cuts,
        dudect_curve_max_abs_t: max_abs_t,
        dudect_curve_max_at_percentile: max_pct,
        dudect_curve_max_cutoff_ticks: max_cap,
        dudect_curve_max_diff_ns: max_diff_ns,
        verdict_4_5,
        verdict_10,
    }
}

// ---------------------------------------------------------------------------
// Pool builders & self-checks
// ---------------------------------------------------------------------------

fn build_pools(sk_bytes: &[u8; SK_SIZE], sk: &SecretKey) -> (
    Vec<U12Input>, // random_a
    Vec<U12Input>, // random_b
    Vec<U12Input>, // perturbed (ok=1 in closure, FO re-enc fails)
    Vec<U12Input>, // flipped (ok=0 in closure, FO re-enc fails; identical ct_x!)
    Vec<U12Input>, // honest (ok=1, FO re-enc succeeds)
    Vec<U12Input>, // sym_valid (valid tag for input.key)
    Vec<U12Input>, // sym_invalid (1-bit flipped tag for input.key)
) {
    let mut rng = Rng::new(0x58_49_50_48_4f_53_32_36);
    let _ = sk_bytes;

    let make_random = |rng: &mut Rng| -> Vec<U12Input> {
        (0..POOL_SIZE)
            .map(|_| {
                let mut inp = U12Input {
                    ct_x: [0u8; CT_SIZE],
                    enc_ct: [0u8; NOTE_PLAINTEXT_SIZE],
                    tag: [0u8; TAG_SIZE],
                    key: [0u8; 32],
                };
                rng.fill_bytes(&mut inp.ct_x);
                rng.fill_bytes(&mut inp.enc_ct);
                rng.fill_bytes(&mut inp.tag);
                rng.fill_bytes(&mut inp.key);
                inp
            })
            .collect()
    };

    let random_a = make_random(&mut rng);
    let random_b = make_random(&mut rng);

    let mut perturbed = Vec::with_capacity(POOL_SIZE);
    let mut flipped = Vec::with_capacity(POOL_SIZE);
    let mut honest = Vec::with_capacity(POOL_SIZE);
    let mut sym_valid = Vec::with_capacity(POOL_SIZE);
    let mut sym_invalid = Vec::with_capacity(POOL_SIZE);

    for i in 0..POOL_SIZE {
        let mut d = [0u8; DIVERSIFIER_SIZE];
        rng.fill_bytes(&mut d);
        let pk_d = sk.public_key(&d);

        let mut m = [0u8; 32];
        rng.fill_bytes(&mut m);

        // Honest encapsulation (ok=1, FO re-enc passes -> accept=1).
        let (ss_honest, ct_honest) = xiphos::encap(&m, &pk_d);
        let mut pt_honest = [0u8; NOTE_PLAINTEXT_SIZE];
        pt_honest[0] = 0x03; // Ironwood lead byte
        pt_honest[1..1 + DIVERSIFIER_SIZE].copy_from_slice(&d);
        rng.fill_bytes(&mut pt_honest[1 + DIVERSIFIER_SIZE..]);
        let mut enc_honest = pt_honest;
        let tag_honest = sym_encrypt(&ss_honest, &mut enc_honest);

        let h_inp = U12Input {
            ct_x: ct_honest,
            enc_ct: enc_honest,
            tag: tag_honest,
            key: ss_honest,
        };
        let mut fb = 0u8;
        let acc_h = audit_xiphos_decap_u12_proper(sk, &h_inp.ct_x, &h_inp.enc_ct, &h_inp.tag, &mut fb);
        assert_eq!(acc_h, 1, "honest input {i} must be accepted by proper_u12");
        assert_eq!(fb, 0x03, "honest input {i} must recover lead byte 0x03");
        let acc_hb = audit_xiphos_decap_u12_broken(sk, &h_inp.ct_x, &h_inp.enc_ct, &h_inp.tag, &mut fb);
        assert_eq!(acc_hb, 1, "honest input {i} must be accepted by broken_u12");
        honest.push(h_inp);

        // Non-FO ciphertext: encrypts `m` to `pk_d` under caller-chosen `bad_r` so
        // PkeDecrypt recovers `m` with 100% certainty, inner AEAD tag VERIFIES (`ok=1`),
        // and Xiphos FO re-encryption check REJECTS (`accept=0`).
        let mut bad_r = [0u8; 32];
        rng.fill_bytes(&mut bad_r);
        let ct_bad_fo = unchecked::pke_encrypt(&bad_r, &pk_d, &m);
        let ss_bad_fo = unchecked::shared_key(&m, &ct_bad_fo);
        let mut enc_pert = pt_honest;
        let tag_pert = sym_encrypt(&ss_bad_fo, &mut enc_pert);

        // Double-check inner tag verifies under ss_bad_fo and Xiphos rejects overall.
        let (ok_check, pt_check) = sym_decrypt_select(&ss_bad_fo, &enc_pert, &tag_pert);
        assert_eq!(ok_check.unwrap_u8(), 1, "perturbed {i} inner tag must verify");
        assert_eq!(&pt_check[1..1 + DIVERSIFIER_SIZE], &d, "perturbed {i} div match");
        let acc_p = audit_xiphos_decap_u12_proper(sk, &ct_bad_fo, &enc_pert, &tag_pert, &mut fb);
        assert_eq!(acc_p, 0, "perturbed {i} must be rejected by FO re-encryption");
        let acc_pb = audit_xiphos_decap_u12_broken(sk, &ct_bad_fo, &enc_pert, &tag_pert, &mut fb);
        assert_eq!(acc_pb, 0, "perturbed {i} must be rejected by broken_u12");

        // Flipped: IDENTICAL `ct_bad_fo` and `enc_pert`, 1 bit flipped in tag -> `ok=0`, FO fails.
        let mut tag_flip = tag_pert;
        tag_flip[i % TAG_SIZE] ^= 1u8 << (i % 8);
        let (ok_flip, _) = sym_decrypt_select(&ss_bad_fo, &enc_pert, &tag_flip);
        assert_eq!(ok_flip.unwrap_u8(), 0, "flipped {i} inner tag must fail");

        perturbed.push(U12Input {
            ct_x: ct_bad_fo,
            enc_ct: enc_pert,
            tag: tag_pert,
            key: ss_bad_fo,
        });
        flipped.push(U12Input {
            ct_x: ct_bad_fo,
            enc_ct: enc_pert,
            tag: tag_flip,
            key: ss_bad_fo,
        });

        // Standalone sym_decrypt_select pools (independent random keys).
        let mut sym_k = [0u8; 32];
        rng.fill_bytes(&mut sym_k);
        let mut sym_pt = [0u8; NOTE_PLAINTEXT_SIZE];
        rng.fill_bytes(&mut sym_pt);
        let mut sym_ct = sym_pt;
        let sym_tag = sym_encrypt(&sym_k, &mut sym_ct);
        let mut sym_tag_bad = sym_tag;
        sym_tag_bad[i % TAG_SIZE] ^= 0x01;
        sym_valid.push(U12Input {
            ct_x: [0u8; CT_SIZE],
            enc_ct: sym_ct,
            tag: sym_tag,
            key: sym_k,
        });
        sym_invalid.push(U12Input {
            ct_x: [0u8; CT_SIZE],
            enc_ct: sym_ct,
            tag: sym_tag_bad,
            key: sym_k,
        });
    }

    (random_a, random_b, perturbed, flipped, honest, sym_valid, sym_invalid)
}

fn run_experiment<F>(
    name: &str,
    description: &str,
    total_traces: usize,
    dit_enabled: bool,
    dit_permitted: bool,
    pool0: &[U12Input],
    pool1: &[U12Input],
    ticks_per_sec: u64,
    seed: u64,
    mut func: F,
) -> ExperimentResult
where
    F: FnMut(&U12Input) -> u8,
{
    assert!(total_traces % 2 == 0);
    let half = total_traces / 2;
    let mut c0 = Vec::with_capacity(half);
    let mut c1 = Vec::with_capacity(half);
    let mut acc0 = 0u64;
    let mut acc1 = 0u64;
    let mut rng = Rng::new(seed);

    if dit_permitted {
        write_dit(dit_enabled);
        let actual = (read_dit() & (1u64 << 24)) != 0;
        assert_eq!(actual, dit_enabled, "DIT state mismatch for {name}");
    }

    // Warmup interleaving.
    for i in 0..WARMUP_ITERS {
        let inp = if (i & 1) == 0 {
            &pool0[i % pool0.len()]
        } else {
            &pool1[i % pool1.len()]
        };
        black_box(func(black_box(inp)));
    }

    let wall_start = Instant::now();
    // Exact balanced random interleaving: draws from remaining counts (no bias).
    let mut rem0 = half;
    let mut rem1 = half;
    while rem0 + rem1 > 0 {
        let pick0 = if rem0 == 0 {
            false
        } else if rem1 == 0 {
            true
        } else {
            (rng.next_u64() & 1) == 0
        };
        let idx = (rng.next_u64() as usize) % POOL_SIZE;
        let inp = if pick0 {
            rem0 -= 1;
            &pool0[idx]
        } else {
            rem1 -= 1;
            &pool1[idx]
        };

        let t0 = read_cntvct();
        let ret = black_box(func(black_box(inp)));
        let t1 = read_cntvct_end();
        let dt = t1.wrapping_sub(t0);

        if pick0 {
            c0.push(dt);
            acc0 += ret as u64;
        } else {
            c1.push(dt);
            acc1 += ret as u64;
        }
    }
    let wall_ms = wall_start.elapsed().as_secs_f64() * 1000.0;

    if dit_permitted && dit_enabled {
        write_dit(false);
    }

    let res = analyze(
        name,
        description,
        dit_enabled,
        c0,
        c1,
        acc0,
        acc1,
        wall_ms,
        ticks_per_sec,
    );
    eprintln!(
        "[{name}] dit={dit_enabled} n={total_traces} wall={:.1}ms p50={}t full_t={:+.3} max_|t|={:.3} (at p{:.4}, diff={:+.3}ns) -> {} (acc={}/{})",
        res.wall_time_ms,
        res.p50_ticks,
        res.full.t_value,
        res.dudect_curve_max_abs_t,
        res.dudect_curve_max_at_percentile,
        res.dudect_curve_max_diff_ns,
        res.verdict_4_5,
        res.accepted_count_class0,
        res.accepted_count_class1,
    );
    res
}

// ---------------------------------------------------------------------------
// Output schema & main
// ---------------------------------------------------------------------------

#[derive(Serialize)]
struct TimerInfo {
    cntfrq_el0_hz: u64,
    cntvct_ns_per_tick: f64,
    mach_timebase_numer: u32,
    mach_timebase_denom: u32,
    cross_check_wall_ms: f64,
    cross_check_cntvct_ms: f64,
    cross_check_mach_ms: f64,
}

#[derive(Serialize)]
struct SystemInfo {
    arch: String,
    os: String,
    cpu_brand: String,
    qos_set_rc: i32,
    rustc_version: String,
    prototype_commit: String,
    note_plaintext_size: usize,
    tag_size: usize,
    xiphos_ct_size: usize,
    pool_size: usize,
    pool_align_bytes: usize,
    warmup_iters: usize,
}

#[derive(Serialize)]
struct FullReport {
    system: SystemInfo,
    timer: TimerInfo,
    dit_probe: DitProbeResult,
    experiments: Vec<ExperimentResult>,
    dit_comparison: Vec<ExperimentResult>,
}

fn sysctl_str(name: &str) -> String {
    Command::new("sysctl")
        .args(["-n", name])
        .output()
        .ok()
        .and_then(|o| String::from_utf8(o.stdout).ok())
        .map(|s| s.trim().to_string())
        .unwrap_or_else(|| "unknown".to_string())
}

fn rustc_ver() -> String {
    Command::new("rustc")
        .arg("--version")
        .output()
        .ok()
        .and_then(|o| String::from_utf8(o.stdout).ok())
        .map(|s| s.trim().to_string())
        .unwrap_or_else(|| "unknown".to_string())
}

fn timer_cross_check(freq: u64, numer: u32, denom: u32) -> TimerInfo {
    let w0 = Instant::now();
    let c0 = read_cntvct();
    let m0 = unsafe { mach_absolute_time() };
    let mut acc = 0u64;
    for i in 0..5_000_000u64 {
        acc = black_box(acc.wrapping_add(i.wrapping_mul(0x9e37_79b9_7f4a_7c15)));
    }
    black_box(acc);
    let m1 = unsafe { mach_absolute_time() };
    let c1 = read_cntvct_end();
    let wall_ms = w0.elapsed().as_secs_f64() * 1000.0;
    let cntvct_ms = (c1.wrapping_sub(c0) as f64) * 1000.0 / (freq as f64);
    let mach_ns = (m1.wrapping_sub(m0) as f64) * (numer as f64) / (denom as f64);
    TimerInfo {
        cntfrq_el0_hz: freq,
        cntvct_ns_per_tick: 1_000_000_000.0 / freq as f64,
        mach_timebase_numer: numer,
        mach_timebase_denom: denom,
        cross_check_wall_ms: wall_ms,
        cross_check_cntvct_ms: cntvct_ms,
        cross_check_mach_ms: mach_ns / 1_000_000.0,
    }
}

fn main() -> ExitCode {
    let args: Vec<String> = std::env::args().collect();
    if args.get(1).map(String::as_str) == Some("probe-dit") {
        return run_dit_probe_self();
    }
    if args.get(1).map(String::as_str) == Some("dit-verify") {
        let out_path = args
            .get(2)
            .cloned()
            .unwrap_or_else(|| "dit_verify.json".to_string());
        let qos_rc = set_high_qos();
        let freq = read_cntfrq();
        let dit_probe = probe_dit_in_child();
        eprintln!("DIT-VERIFY qos={qos_rc} freq={freq} dit_permitted={}", dit_probe.permitted);
        let sk_bytes: [u8; SK_SIZE] = [
            0x42, 0x19, 0xa7, 0x33, 0x5c, 0xe1, 0x08, 0x9f, 0x2d, 0x6b, 0x84, 0xf0, 0x11, 0x7e,
            0xc5, 0x3a, 0x90, 0x24, 0x66, 0xd8, 0x4f, 0xb3, 0x02, 0xe7, 0x58, 0xca, 0x71, 0x39,
            0x8d, 0x05, 0xfe, 0x61,
        ];
        let sk = SecretKey::from_bytes(&sk_bytes);
        let (random_a, random_b, _pert, _flip, honest, _sv, _si) = build_pools(&sk_bytes, &sk);
        let mut fb = 0u8;
        let mut v = Vec::new();
        // A/A control with DIT=1 (2M traces)
        v.push(run_experiment(
            "verify_aa_2m_dit1",
            "2M A/A null control with DIT=1",
            2_000_000,
            true,
            dit_probe.permitted,
            &random_a,
            &random_b,
            freq,
            0x1234_0000_0000_0001,
            |inp| audit_xiphos_decap_u12_proper_no_memcpy(&sk, &inp.ct_x, &inp.enc_ct, &inp.tag, &mut fb),
        ));
        // 3 interleaved DIT=0 / DIT=1 pairs on honest_vs_random_no_memcpy (1M each)
        for rep in 1..=3 {
            v.push(run_experiment(
                &format!("verify_honest_vs_rand_nomemcpy_rep{rep}_dit0"),
                "Verify DIT=0 vs DIT=1 on honest vs random (no memcpy)",
                1_000_000,
                false,
                dit_probe.permitted,
                &honest,
                &random_a,
                freq,
                0x2345_0000_0000_0000 + rep * 31,
                |inp| audit_xiphos_decap_u12_proper_no_memcpy(&sk, &inp.ct_x, &inp.enc_ct, &inp.tag, &mut fb),
            ));
            v.push(run_experiment(
                &format!("verify_honest_vs_rand_nomemcpy_rep{rep}_dit1"),
                "Verify DIT=0 vs DIT=1 on honest vs random (no memcpy)",
                1_000_000,
                true,
                dit_probe.permitted,
                &honest,
                &random_a,
                freq,
                0x3456_0000_0000_0000 + rep * 37,
                |inp| audit_xiphos_decap_u12_proper_no_memcpy(&sk, &inp.ct_x, &inp.enc_ct, &inp.tag, &mut fb),
            ));
        }
        // Check proper_u12_honest_vs_random WITH original Option::from memcpy under DIT=1 too!
        v.push(run_experiment(
            "verify_honest_vs_rand_with_memcpy_dit1",
            "Original honest vs random (with Option::from 564B memcpy) under DIT=1",
            1_000_000,
            true,
            dit_probe.permitted,
            &honest,
            &random_a,
            freq,
            0x4567_0000_0000_0001,
            |inp| audit_xiphos_decap_u12_proper(&sk, &inp.ct_x, &inp.enc_ct, &inp.tag, &mut fb),
        ));
        let json = serde_json::to_string_pretty(&v).expect("serialize dit-verify JSON");
        std::fs::write(&out_path, json).expect("write dit_verify.json");
        eprintln!("Saved dit-verify results to {out_path}");
        return ExitCode::SUCCESS;
    }
    if args.get(1).map(String::as_str) == Some("diag") {
        let out_path = args
            .get(2)
            .cloned()
            .unwrap_or_else(|| "diag_results.json".to_string());
        let qos_rc = set_high_qos();
        let freq = read_cntfrq();
        let dit_probe = probe_dit_in_child();
        eprintln!("DIAG qos={qos_rc} freq={freq} dit_permitted={}", dit_probe.permitted);
        let sk_bytes: [u8; SK_SIZE] = [
            0x42, 0x19, 0xa7, 0x33, 0x5c, 0xe1, 0x08, 0x9f, 0x2d, 0x6b, 0x84, 0xf0, 0x11, 0x7e,
            0xc5, 0x3a, 0x90, 0x24, 0x66, 0xd8, 0x4f, 0xb3, 0x02, 0xe7, 0x58, 0xca, 0x71, 0x39,
            0x8d, 0x05, 0xfe, 0x61,
        ];
        let sk = SecretKey::from_bytes(&sk_bytes);
        let (random_a, random_b, perturbed, flipped, honest, _sv, _si) =
            build_pools(&sk_bytes, &sk);
        let mut fb = 0u8;
        let mut diag_exps = Vec::new();
        // Check A/A at 2M traces for DIT=0 and DIT=1
        diag_exps.push(run_experiment(
            "diag_aa_2m_dit0",
            "2M A/A null control with DIT=0",
            2_000_000,
            false,
            dit_probe.permitted,
            &random_a,
            &random_b,
            freq,
            0xaaaa_0000_0000_0001,
            |inp| audit_xiphos_decap_u12_proper_no_memcpy(&sk, &inp.ct_x, &inp.enc_ct, &inp.tag, &mut fb),
        ));
        // 3 interleaved DIT=0 / DIT=1 replicates on proper_u12_perturbed_vs_flipped (2M each)
        for rep in 1..=3 {
            diag_exps.push(run_experiment(
                &format!("diag_pert_vs_flip_rep{rep}_dit0"),
                "Replicate: proper_u12_no_memcpy perturbed vs flipped with DIT=0",
                2_000_000,
                false,
                dit_probe.permitted,
                &perturbed,
                &flipped,
                freq,
                0xbbbb_0000_0000_0000 + rep * 17,
                |inp| audit_xiphos_decap_u12_proper_no_memcpy(&sk, &inp.ct_x, &inp.enc_ct, &inp.tag, &mut fb),
            ));
            if dit_probe.permitted {
                diag_exps.push(run_experiment(
                    &format!("diag_pert_vs_flip_rep{rep}_dit1"),
                    "Replicate: proper_u12_no_memcpy perturbed vs flipped with DIT=1",
                    2_000_000,
                    true,
                    true,
                    &perturbed,
                    &flipped,
                    freq,
                    0xcccc_0000_0000_0000 + rep * 19,
                    |inp| audit_xiphos_decap_u12_proper_no_memcpy(&sk, &inp.ct_x, &inp.enc_ct, &inp.tag, &mut fb),
                ));
            }
        }
        // Honest vs random WITHOUT caller Option::from 564-byte memcpy (DIT=0 and DIT=1)
        diag_exps.push(run_experiment(
            "diag_honest_vs_random_no_memcpy_dit0",
            "Isolated proper_u12 (no Option::from memcpy): honest vs random with DIT=0",
            2_000_000,
            false,
            dit_probe.permitted,
            &honest,
            &random_a,
            freq,
            0xdddd_0000_0000_0001,
            |inp| audit_xiphos_decap_u12_proper_no_memcpy(&sk, &inp.ct_x, &inp.enc_ct, &inp.tag, &mut fb),
        ));
        if dit_probe.permitted {
            diag_exps.push(run_experiment(
                "diag_honest_vs_random_no_memcpy_dit1",
                "Isolated proper_u12 (no Option::from memcpy): honest vs random with DIT=1",
                2_000_000,
                true,
                true,
                &honest,
                &random_a,
                freq,
                0xdddd_0000_0000_0002,
                |inp| audit_xiphos_decap_u12_proper_no_memcpy(&sk, &inp.ct_x, &inp.enc_ct, &inp.tag, &mut fb),
            ));
        }
        // Reverse-order check on perturbed vs flipped: swap pool0 and pool1 to rule out harness asymmetry
        diag_exps.push(run_experiment(
            "diag_flip_vs_pert_swapped_dit0",
            "Swapped class labels: flipped vs perturbed (no_memcpy) with DIT=0",
            2_000_000,
            false,
            dit_probe.permitted,
            &flipped,
            &perturbed,
            freq,
            0xeeee_0000_0000_0001,
            |inp| audit_xiphos_decap_u12_proper_no_memcpy(&sk, &inp.ct_x, &inp.enc_ct, &inp.tag, &mut fb),
        ));
        let json = serde_json::to_string_pretty(&diag_exps).expect("serialize diag JSON");
        std::fs::write(&out_path, json).expect("write diag_results.json");
        eprintln!("Saved diag results to {out_path}");
        return ExitCode::SUCCESS;
    }

    let out_path = args
        .get(1)
        .cloned()
        .unwrap_or_else(|| "results.json".to_string());

    let qos_rc = set_high_qos();
    let freq = read_cntfrq();
    let (numer, denom) = mach_timebase();
    let timer = timer_cross_check(freq, numer, denom);
    eprintln!(
        "Timer: cntfrq_el0={} Hz ({:.3} ns/tick), mach_timebase={}/{}, cross-check wall={:.3}ms cntvct={:.3}ms mach={:.3}ms",
        timer.cntfrq_el0_hz,
        timer.cntvct_ns_per_tick,
        timer.mach_timebase_numer,
        timer.mach_timebase_denom,
        timer.cross_check_wall_ms,
        timer.cross_check_cntvct_ms,
        timer.cross_check_mach_ms,
    );

    let dit_probe = probe_dit_in_child();
    eprintln!("DIT probe: {dit_probe:?}");

    let sk_bytes: [u8; SK_SIZE] = [
        0x42, 0x19, 0xa7, 0x33, 0x5c, 0xe1, 0x08, 0x9f, 0x2d, 0x6b, 0x84, 0xf0, 0x11, 0x7e, 0xc5,
        0x3a, 0x90, 0x24, 0x66, 0xd8, 0x4f, 0xb3, 0x02, 0xe7, 0x58, 0xca, 0x71, 0x39, 0x8d, 0x05,
        0xfe, 0x61,
    ];
    let sk = SecretKey::from_bytes(&sk_bytes);
    let (random_a, random_b, perturbed, flipped, honest, sym_valid, sym_invalid) =
        build_pools(&sk_bytes, &sk);
    eprintln!("Pools built & verified (POOL_SIZE={POOL_SIZE}, align={}).", core::mem::align_of::<U12Input>());

    let mut fb = 0u8;
    let mut experiments = Vec::with_capacity(5);

    // 1. Null A/A control: 500,000 traces
    experiments.push(run_experiment(
        "null_ctrl_aa_random_vs_random",
        "A/A harness sanity check: two independent random ciphertext pools through proper_u12",
        500_000,
        false,
        dit_probe.permitted,
        &random_a,
        &random_b,
        freq,
        0x1111_2222_3333_4444,
        |inp| audit_xiphos_decap_u12_proper(&sk, &inp.ct_x, &inp.enc_ct, &inp.tag, &mut fb),
    ));

    // 2. Positive control (broken_u12): 500,000 traces
    experiments.push(run_experiment(
        "pos_ctrl_broken_u12_perturbed_vs_flipped",
        "Positive control: branching chacha20poly1305 (skips ChaCha20 on bad tag) on identical non-FO ct_x",
        500_000,
        false,
        dit_probe.permitted,
        &perturbed,
        &flipped,
        freq,
        0x2222_3333_4444_5555,
        |inp| audit_xiphos_decap_u12_broken(&sk, &inp.ct_x, &inp.enc_ct, &inp.tag, &mut fb),
    ));

    // 3. Proper sym_decrypt_select valid vs invalid: 2,000,000 traces
    experiments.push(run_experiment(
        "proper_sym_select_valid_vs_invalid",
        "Standalone branchless sym_decrypt_select::<564>: valid tag vs 1-bit flipped tag",
        2_000_000,
        false,
        dit_probe.permitted,
        &sym_valid,
        &sym_invalid,
        freq,
        0x3333_4444_5555_6666,
        |inp| audit_sym_decrypt_select_564(&inp.key, &inp.enc_ct, &inp.tag, &mut fb),
    ));

    // 4. Primary PC/U-12 oracle (proper_u12 perturbed vs flipped): 2,000,000 traces
    experiments.push(run_experiment(
        "proper_u12_perturbed_vs_flipped",
        "Primary U-12/PC oracle: proper_u12 on identical non-FO ct_x, valid inner tag vs 1-bit flipped tag",
        2_000_000,
        false,
        dit_probe.permitted,
        &perturbed,
        &flipped,
        freq,
        0x4444_5555_6666_7777,
        |inp| audit_xiphos_decap_u12_proper(&sk, &inp.ct_x, &inp.enc_ct, &inp.tag, &mut fb),
    ));

    // 5. Proper u12 honest vs random: 2,000,000 traces
    experiments.push(run_experiment(
        "proper_u12_honest_vs_random",
        "End-to-end proper_u12: honest valid encapsulation (accept=1) vs random ciphertext (accept=0)",
        2_000_000,
        false,
        dit_probe.permitted,
        &honest,
        &random_a,
        freq,
        0x5555_6666_7777_8888,
        |inp| audit_xiphos_decap_u12_proper(&sk, &inp.ct_x, &inp.enc_ct, &inp.tag, &mut fb),
    ));

    // DIT=1 comparison runs if EL0 permits MSR DIT.
    let mut dit_comparison = Vec::new();
    if dit_probe.permitted && dit_probe.dit_bit_was_set_after_enable {
        dit_comparison.push(run_experiment(
            "dit1_proper_sym_select_valid_vs_invalid",
            "DIT=1 comparison: standalone sym_decrypt_select::<564> valid vs 1-bit flipped tag",
            2_000_000,
            true,
            true,
            &sym_valid,
            &sym_invalid,
            freq,
            0x6666_7777_8888_9999,
            |inp| audit_sym_decrypt_select_564(&inp.key, &inp.enc_ct, &inp.tag, &mut fb),
        ));
        dit_comparison.push(run_experiment(
            "dit1_proper_u12_perturbed_vs_flipped",
            "DIT=1 comparison: primary U-12/PC oracle proper_u12 perturbed vs flipped",
            2_000_000,
            true,
            true,
            &perturbed,
            &flipped,
            freq,
            0x7777_8888_9999_aaaa,
            |inp| audit_xiphos_decap_u12_proper(&sk, &inp.ct_x, &inp.enc_ct, &inp.tag, &mut fb),
        ));
    }

    let report = FullReport {
        system: SystemInfo {
            arch: std::env::consts::ARCH.to_string(),
            os: std::env::consts::OS.to_string(),
            cpu_brand: sysctl_str("machdep.cpu.brand_string"),
            qos_set_rc: qos_rc,
            rustc_version: rustc_ver(),
            prototype_commit: PROTO_COMMIT.to_string(),
            note_plaintext_size: NOTE_PLAINTEXT_SIZE,
            tag_size: TAG_SIZE,
            xiphos_ct_size: CT_SIZE,
            pool_size: POOL_SIZE,
            pool_align_bytes: core::mem::align_of::<U12Input>(),
            warmup_iters: WARMUP_ITERS,
        },
        timer,
        dit_probe,
        experiments,
        dit_comparison,
    };

    let json = serde_json::to_string_pretty(&report).expect("serialize JSON");
    std::fs::write(&out_path, json).expect("write results.json");
    eprintln!("Saved results to {out_path}");
    ExitCode::SUCCESS
}
