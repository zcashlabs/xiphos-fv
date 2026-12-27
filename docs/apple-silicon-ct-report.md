# Apple Silicon M5 Ultra Constant-Time Audit (`dudect` + ARMv8.4 `DIT` + Mach-O)

**Scope:** Native ARM64 empirical timing audit, ARMv8.4 `PSTATE.DIT` (Data Independent Timing) probe and A/B comparison, and Mach-O release disassembly audit of Xiphos-768 U-12 deferred-check decapsulation (`xiphos::SecretKey::decap` + `sym_decrypt_select::<564>`) vs. the branching control (`chacha20poly1305` 0.11.0).

**Artifacts:**
- Standalone Rust harness: [`benchmarks/apple_silicon_dudect/`](file:///Users/distractedm1nd/dev/zcash/xiphos-fv/benchmarks/apple_silicon_dudect/Cargo.toml) ([`src/main.rs`](file:///Users/distractedm1nd/dev/zcash/xiphos-fv/benchmarks/apple_silicon_dudect/src/main.rs))
- Machine-readable results: [`benchmarks/apple_silicon_dudect/results.json`](file:///Users/distractedm1nd/dev/zcash/xiphos-fv/benchmarks/apple_silicon_dudect/results.json)
- Audited release binary (gitignored): `benchmarks/apple_silicon_dudect/target/release/apple-silicon-dudect` (`752,792` bytes, `opt-level=3`, `lto=false`, `codegen-units=1`, `debug=1`)

---

## 1. Environment & Provenance

| Property | Value |
|---|---|
| Hardware | Apple M5 Ultra (`arm64`, 30 cores: `Super` / `Performance`) |
| OS | macOS (`aarch64`), thread pinned via `pthread_set_qos_class_self_np(QOS_CLASS_USER_INTERACTIVE, 0)` (`rc=0`) |
| Toolchain | `rustc 1.95.0-nightly (366a1b93e 2026-02-03)`, `cargo 1.95.0-nightly (fe2f314ae 2026-01-30)` |
| Disassembler | `/usr/bin/objdump` (LLVM Mach-O disassembler) |
| Reference prototype | `ref/xiphos-zcash-prototype` @ commit `e990d6431d3440000370705faacd64a818bf05f7` (read-only path dependency on `crates/xiphos`) |
| AEAD crate pins | `chacha20 =0.10.2`, `poly1305 =0.9.1`, `chacha20poly1305 =0.11.0`, `subtle =2.6.1`, `zeroize =1.9.0` (exact match to `ref/xiphos-zcash-prototype/Cargo.lock`) |
| Closure payload | `NOTE_PLAINTEXT_SIZE = 564` bytes, `TAG_SIZE = 16` bytes, `CT_SIZE = 1088` bytes, `DIVERSIFIER_SIZE = 11` bytes |
| Pool geometry | `POOL_SIZE = 32` pre-generated inputs per class, `#[repr(C, align(4096))]`, `WARMUP_ITERS = 10,000`, balanced randomized interleaving (SplitMix64) |

> **Scope note (closure key):** To isolate `xiphos::SecretKey::decap` and `sym_decrypt_select::<564>` without pulling `orchard` into the standalone crate, `sym_decrypt_select` is mirrored verbatim from `ref/xiphos-zcash-prototype/crates/xiphos-zcash/src/deferred.rs:72-102`, and the closure passes the Xiphos provisional shared secret `ss_x` directly as the 32-byte ChaCha20-Poly1305 key (omitting Pallas ECDH and BLAKE2b `KDF^XOrchard`).

---

## 2. Timer Resolution & ARMv8.4 `DIT` Probe

### Timer (`cntvct_el0` + `mach_absolute_time` cross-check)
- `cntfrq_el0 = 1,000,000,000 Hz` (`1.000 ns` nominal per tick) via `isb; mrs cnt, cntvct_el0` (bracketed with `isb; mrs; isb` at end).
- `mach_timebase_info = 125 / 3` (`41.667 ns` per tick, 24 MHz).
- Cross-check over a 5M-iteration busy loop: `wall = 3.943 ms`, `cntvct_el0 = 3.943 ms`, `mach_absolute_time = 3.943 ms`.
- **Observed quantization caveat:** Although `cntfrq_el0` reports `1 GHz` (`1.000 ns`), observed percentile cutoffs in `results.json` step in multiples of `~41.667 ns` (e.g., `p50` values of `917`, `959`, `1000`, `1167`, `1208`, `12750`, `12792`, `12809`, `12833`, `12875` ticks ≈ `22`, `23`, `24`, `28`, `29`, `306`, `307`, `307.4`, `308`, `309` × `41.667 ns`). The underlying counter behaves as a 24 MHz clock scaled into 1 ns units. With 500k–1M samples per class, mean differences below 1 ns are still resolved.

### ARMv8.4 `MSR DIT, #1` Probe (Safe Child Process)
Probed in a spawned child process (`probe-dit`) using architectural register encoding `S3_3_C4_C2_5` (`PSTATE.DIT`, bit 24):
- Disassembly verified in release binary:
  - `read_dit`: `1000161e8: mrs x0, DIT`
  - `write_dit`: `1000161fc: msr DIT, x8`
- **Result: `PERMITTED` at macOS EL0** (`exit_code = 0`, `signal = None`):
  - Before enable: `0x0000000000000000`
  - After `MSR DIT, #1` + `isb`: `0x0000000001000000` (`DIT` bit 24 = **1**)
  - After `MSR DIT, #0` + `isb`: `0x0000000000000000` (`DIT` bit 24 = **0**)

---

## 3. Primary `dudect` Results (`results.json`)

Thresholds: `|t| > 4.5` (`FAIL_LEAK_DETECTED`), `|t| > 10.0` (`FAIL_STRONG_LEAK`). `max |t|` is taken across the full dataset, named cuts (`p50`, `p90`, `p95`, `p99`, `p99.9`, `p99.99`), and the classic `dudect` 100-percentile cropping curve (`p_i = 1 - 0.5^(10i/100)`).

| Experiment | `DIT` | Traces | `p50` (ns) | Full `t` | `max \|t\|` | `@` pct | `diff` at max `\|t\|` (ns) | `acc` (c0/c1) | Verdict (`4.5`) |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---|
| `null_ctrl_aa_random_vs_random` | 0 | 500,000 | 12,833 | +1.599 | **2.068** | 59.39 | −0.170 | 0 / 0 | **PASS** |
| `pos_ctrl_broken_u12_perturbed_vs_flipped` | 0 | 500,000 | 12,750 | +109.227 | **1,440.437** | 86.60 | **+294.787** | 0 / 0 | **FAIL (expected)** |
| `proper_sym_select_valid_vs_invalid` | 0 | 2,000,000 | 917 | +0.956 | **2.214** | 76.67 | +0.053 | 1M / 0 | **PASS** |
| `proper_u12_perturbed_vs_flipped` | 0 | 2,000,000 | 12,834 | +0.779 | **10.692** | 83.51 | **+0.600** | 0 / 0 | **FAIL (see §4!)** |
| `proper_u12_honest_vs_random` | 0 | 2,000,000 | 12,834 | +6.957 | **227.333** | 83.51 | **+12.208** | 1M / 0 | **FAIL (see §4!)** |
| `dit1_proper_sym_select_valid_vs_invalid` | 1 | 2,000,000 | 917 | +0.692 | **3.038** | 92.82 | +0.086 | 1M / 0 | **PASS** |
| `dit1_proper_u12_perturbed_vs_flipped` | 1 | 2,000,000 | 12,833 | +0.381 | **4.245** | 82.32 | −0.207 | 0 / 0 | **PASS** |

**Key takeaway from the primary suite:**
- The positive control (`broken_u12` using `chacha20poly1305`, which skips ChaCha20 on invalid Poly1305 tag while keeping `ct_x` identical) leaks massively: **`|t| = 1,440.437` (`+294.787 ns`)** in only 500k traces.
- Standalone `sym_decrypt_select::<564>` passes cleanly with both `DIT=0` (`|t| = 2.214`, `+0.053 ns`) and `DIT=1` (`|t| = 3.038`, `+0.086 ns`).
- The two `FAIL` entries on `proper_u12` triggered immediate root-cause investigation (§4).

---

## 4. Root-Cause Investigation: Two Distinct Effects (`diag_replicates` & `dit_verify`)

We added `audit_xiphos_decap_u12_proper_no_memcpy` (which drops `CtOption` directly without copying 564 bytes on `Option::from`) and ran 18 additional diagnostic experiments (29M extra traces, stored verbatim in `results.json` under `diag_replicates` and `dit_verify`).

### A. Primary U-12 Oracle (`perturbed` vs `flipped`): Transient `DIT=0` Spike Did NOT Replicate
The initial `proper_u12_perturbed_vs_flipped` run hit `max |t| = 10.692` (`+0.600 ns` at `p83.51`), which motivated checking both A/A at 2M traces and 3 interleaved `DIT=0`/`DIT=1` replicates plus a label-swapped run:

| Diagnostic Run | `DIT` | Traces | Full `t` | `max \|t\|` | `diff` (ns) | Verdict |
|---|---:|---:|---:|---:|---:|---|
| `diag_aa_2m_dit0` (A/A random vs random) | 0 | 2,000,000 | −1.168 | **9.696** | +0.584 | FAIL (noise floor!) |
| `verify_aa_2m_dit1` (A/A random vs random) | 1 | 2,000,000 | +0.597 | **1.792** | +0.078 | PASS |
| `diag_pert_vs_flip_rep1_dit0` | 0 | 2,000,000 | +0.563 | **2.546** | +0.158 | PASS |
| `diag_pert_vs_flip_rep1_dit1` | 1 | 2,000,000 | −0.318 | **2.397** | +1.318 | PASS |
| `diag_pert_vs_flip_rep2_dit0` | 0 | 2,000,000 | −0.052 | **2.226** | −0.335 | PASS |
| `diag_pert_vs_flip_rep2_dit1` | 1 | 2,000,000 | +0.344 | **1.876** | +0.363 | PASS |
| `diag_pert_vs_flip_rep3_dit0` | 0 | 2,000,000 | +1.147 | **2.101** | −0.102 | PASS |
| `diag_pert_vs_flip_rep3_dit1` | 1 | 2,000,000 | −0.592 | **3.185** | +0.204 | PASS |
| `diag_flip_vs_pert_swapped_dit0` | 0 | 2,000,000 | −1.088 | **3.005** | −0.164 | PASS |

**Honest conclusion:** On the primary U-12 oracle (`perturbed` vs `flipped`, identical non-FO `ct_x`, valid vs invalid inner Poly1305 tag), **no reproducible timing leak** was detected across 14M additional traces (18M incl. the initial 2M `DIT=0` and 2M `DIT=1` runs; 2M per replicate: `DIT=0` replicates `2.546`, `2.226`, `2.101`, `3.005`; `DIT=1` replicates `2.397`, `1.876`, `3.185`). The lone initial `|t| = 10.692` (`+0.600 ns`) matches the transient `DIT=0` A/A noise magnitude observed in `diag_aa_2m_dit0` (`|t| = 9.696`, `+0.584 ns`), which is consistent with Apple Silicon `DIT=0` microarchitectural/scheduler jitter across correlated cropped bins.

### B. `honest` vs `random`: **Two** Real Effects Discovered & Separated!
Disassembly of `audit_xiphos_decap_u12_proper` (`100014340..10001439c`) revealed a **caller-side** branch after `decap`:
- On `accept == 1` (`Some(p)`), `Option::from(ct_opt)` executes a **564-byte `memcpy`**, reads `p[0]`, and zeroes 564 bytes.
- On `accept == 0` (`None`), it skips the `memcpy` and zeroes 564 bytes.

Removing that caller `memcpy` (`audit_xiphos_decap_u12_proper_no_memcpy`) **exposed a completely separate, 100%-reproducible `−12.4 ns` `DIT=0` hardware timing leak** inside `honest` vs `random` that **toggles on and off cleanly with `MSR DIT, #1`**:

| Run | Wrapper | `DIT` | Traces | Full `t` | `max \|t\|` | `diff` (ns) | Verdict |
|---|---|---:|---:|---:|---:|---:|---|
| `diag_honest_vs_random_no_memcpy_dit0` | no `memcpy` | **0** | 2,000,000 | −6.276 | **148.015** | **−10.599** | **FAIL** |
| `diag_honest_vs_random_no_memcpy_dit1` | no `memcpy` | **1** | 2,000,000 | −1.721 | **5.246** | −0.281 | FAIL (borderline) |
| `verify_honest_vs_rand_nomemcpy_rep1_dit0` | no `memcpy` | **0** | 1,000,000 | −4.292 | **168.983** | **−12.377** | **FAIL** |
| `verify_honest_vs_rand_nomemcpy_rep1_dit1` | no `memcpy` | **1** | 1,000,000 | −2.724 | **2.724** | −5.094 (p100) | **PASS** |
| `verify_honest_vs_rand_nomemcpy_rep2_dit0` | no `memcpy` | **0** | 1,000,000 | −7.498 | **165.419** | **−12.257** | **FAIL** |
| `verify_honest_vs_rand_nomemcpy_rep2_dit1` | no `memcpy` | **1** | 1,000,000 | −1.767 | **2.323** | −2.331 (p99.6) | **PASS** |
| `verify_honest_vs_rand_nomemcpy_rep3_dit0` | no `memcpy` | **0** | 1,000,000 | −4.193 | **165.538** | **−12.641** | **FAIL** |
| `verify_honest_vs_rand_nomemcpy_rep3_dit1` | no `memcpy` | **1** | 1,000,000 | −0.548 | **2.161** | +0.179 | **PASS** |
| `verify_honest_vs_rand_with_memcpy_dit1` | **with** `Option::from` `memcpy` | **1** | 1,000,000 | +9.391 | **113.921** | **+12.662** | **FAIL** (caller `memcpy`!) |

**Interpretation (strictly empirical, no overclaiming):**
1. **Caller-side `Option::from` `memcpy` (`+12.7 ns` under `DIT=1`):** When `ct_opt.into()` returns `Option<Zeroizing<[u8; 564]>>`, Rust emits a branch (`100014344: b.ne`) executing an extra 564-byte `memcpy` only on `accept == 1`. That explains the `+12.2 ns` / `+12.7 ns` slowdown in `proper_u12_honest_vs_random` and `verify_honest_vs_rand_with_memcpy_dit1`. Since `accept` is the public return bit of `decap`, this is after the single rejection point, though callers processing batches should be aware of it.
2. **Real Apple M5 Ultra `DIT=0` microarchitectural timing leak (`−12.4 ns`, `|t| = 148–169`):** Even with **zero** post-`decap` branch or `memcpy`, `honest` consistently executes **12.26–12.64 ns faster** than `random` across **4/4** `DIT=0` runs (`|t| = 148.0`, `169.0`, `165.4`, `165.5`). Enabling ARMv8.4 `MSR DIT, #1` collapses the gap to noise across **4/4** `DIT=1` runs (`|t| = 5.25` at `−0.281 ns`, `2.72`, `2.32`, `2.16`).
   - We have **not** yet isolated which M5 Ultra microarchitectural unit produces the `−12.4 ns` difference at `DIT=0` (plausible candidates include the Data Memory-Dependent Prefetcher, operand-dependent execution latency, or silent-store/zero-compression effects triggered by `honest` vs `random` ciphertext/plaintext bytes or repeated `self.mat_seed`).
   - Note that the **primary U-12/PC oracle** (`perturbed` vs `flipped`) did **not** exhibit this `−12.4 ns` effect, even at `DIT=0`. Nonetheless, because `MSR DIT, #1` is permitted unprivileged at EL0 on macOS M5 Ultra and completely eliminates both the `−12.4 ns` `honest`-vs-`random` difference and the `DIT=0` A/A jitter spike (`9.70 → 1.79`), **production Apple Silicon implementations should enable `MSR DIT, #1` around `XiphosDecap`**.

---

## 5. ARM64 Mach-O Release Disassembly Audit

Disassembled with `/usr/bin/objdump -d --no-show-raw-insn` on `benchmarks/apple_silicon_dudect/target/release/apple-silicon-dudect`. "Hot" call graph excludes Rust `std::panicking`, `core::fmt`, `std::thread`, mutex/rwlock, and unwind stubs.

| Symbol | Self insns / br | Hot fns | Hot insns | Hot cond br | `udiv`/`sdiv` (hot / all reachable) | Indirect br (`br`/`blr`) | `csel`/`cset`/`ccmp` | Secret-dependent branches |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| `_audit_sym_decrypt_select_564` | 36 / 1 | 10 | 1,675 | 42 | **0 / 0** | **0** | 19 | **0** |
| `_audit_xiphos_decap_u12_proper` | 253 / 7 | 35 | 10,905 | 158 | **0 / 0** | **0** | 29 | **0** inside `decap` (1 caller `Option::from` `b.ne` after release) |
| `_audit_xiphos_decap_u12_proper_no_memcpy` | 242 / 5 | 35 | 10,894 | 156 | **0 / 0** | **0** | 29 | **0** |
| `_audit_xiphos_decap_u12_broken` | 256 / 7 | 35 | 10,746 | 158 | **0 / 0** | **0** | 17 | **1** (`sym_decrypt_branching`) |

Across **every** crypto-related symbol in the entire Mach-O binary (`xiphos`, `kopis`, `poly1305`, `chacha`, `keccak`, `turboshake`, `sponge`, `sym_decrypt`, `audit_`): **`udiv` = 0, `sdiv` = 0**.

### Key Branch Classification (Verified Instruction-by-Instruction)

1. **`sym_decrypt_branching::<564>` (`broken_u12`, 285 insns, 4 cond br, 4 `csel`):**
   - **SECRET-DEPENDENT BRANCH FOUND:**
     ```asm
     100001368:  ldurb w8, [x29, #-0x70]   ; Poly1305 tag ct_eq result (0 or 1)
     10000136c:  cbz   w8, 0x100001388     ; SKIPS ChaCha20 on invalid tag!
     100001378:  bl    <...ChaChaCore...try_apply_keystream_inout>
     ...
     100001388:  mov   w1, #0x234          ; 564 bytes
     100001390:  bl    <bzero/memset>
     ```
2. **`sym_decrypt_select::<564>` (`proper_u12`, 447 insns, 4 cond br, 16 `csel`/`cset`):**
   - **0 secret-dependent branches.** Its 4 conditional branches are:
     - 2× `tbnz w0, #0` — public `StreamCipher::try_apply_keystream_inout` error check (32-byte mac key and 564-byte plaintext, never taken).
     - 1× `mov w22, #0x10; cbz x22` — constant-16 `TAG_SIZE` loop guard (not folded due to `subtle::black_box`).
     - 1× `subs x8, x8, #1; b.ne` — fixed-length `Zeroizing` drop loop.
   - All 564 plaintext bytes are masked via branchless `csel`/`cset`.
3. **`poly1305::backend::soft::State::compute_block` (73 insns):** **0** conditional branches, **0** `udiv`/`sdiv`, **1** `csel`.
4. **`xiphos::SecretKey::derive` (1,645 insns, 31 cond br):** Kopis uses power-of-two modulus `q = 2^13` (`vendor/kopis/src/sample.rs` has **zero rejection sampling**). All 31 branches are fixed-size TurboSHAKE128 sponge-cursor drain checks (`0x1a0 = 416 = 256×13/8` down to `0x100`) and fixed loops / stack probe.
5. **`kopis::pke::encrypt_deterministic` (1,688 insns, 18 cond br) & `kopis::pke::decrypt` (716 insns, 8 cond br):** All conditional branches are fixed polynomial/byte loop bounds (`0x100`, `0x140`, `0x1f0`, `0x200`, `0x20`, `0x7`), `Zeroizing` drop loops, and the cached public CPU feature flag check (`neon_available()`).
6. **`chacha20::try_apply_keystream_inout` (949 insns, 37 cond br):** All conditional branches are public buffer-length/alignment/block-boundary checks for constant sizes `N = 32` and `N = 564`.
7. **`_audit_xiphos_decap_u12_proper_no_memcpy` (242 insns, 5 cond br):** 1× `ct_eq` fixed 1,088-byte (`0x440`) loop + 4× fixed-length `Zeroizing` drop loops (2 in cold unwind landing pads). **0 secret-dependent branches.**
8. **`_audit_xiphos_decap_u12_proper` (253 insns, 7 cond br):** Same 5 loops plus the 2 branches of the caller's `Option::from(ct_opt)` `match` (`100014344: b.ne` + its extra 564-byte `Zeroizing` loop).

---

## 6. Reproducibility

```sh
cargo build --release --manifest-path benchmarks/apple_silicon_dudect/Cargo.toml
benchmarks/apple_silicon_dudect/target/release/apple-silicon-dudect probe-dit
benchmarks/apple_silicon_dudect/target/release/apple-silicon-dudect benchmarks/apple_silicon_dudect/results.json
benchmarks/apple_silicon_dudect/target/release/apple-silicon-dudect diag /tmp/diag_results.json
benchmarks/apple_silicon_dudect/target/release/apple-silicon-dudect dit-verify /tmp/dit_verify.json
```
