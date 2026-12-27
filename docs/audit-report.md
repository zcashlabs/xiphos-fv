# Xiphos Formal Verification Audit Report

**Commit audited:** `2dd301978a262d9ceaf487668b7aed49ddeb48bf` (plus uncommitted audit-driven polish in `Xiphos/Capstones.lean` from swarm message `#19`; upstream draft spec pinned to `zcash/zips` PR #1499 commit `b31d2534e9d2c3deb490affe4e124398962ae8bf`, `docs/draft-str4d-xiphos.md`, `docs/draft-str4d-full-pq-privacy.md`, and `ref/xiphos-zcash-prototype/`).

**Lead verdict:** **Spec incomplete (and wrong in one encoding-rejection claim); prototype implementation faithful on Xiphos-768 KEM but diverges on draft note-closure constant-time requirements and omits Sapling; Lean formalization faithfully models Xiphos, Kopis PKE, Batch, U-12, and classical-ROM/MLWR reductions with explicit residual and wiring boundaries; trusted base fully disclosed (standard Lean axioms only, 0 `sorry`, 0 `native_decide`, 0 `@[csimp]`).**

**Tag counts (spec wrong vs. spec incomplete kept separate):**
- `Spec wrong, implementation follows it`: **0**
- `Spec wrong in a claim, implementation correctly ignores it`: **1**
- `Implementation diverges from a correct spec`: **2**
- `Formalization vacuous`: **0**
- `Formalization proves a different statement`: **0**
- `Spec underdetermines acceptance`: **0**
- `Spec incomplete, implementation or formalization fills it`: **6**
- `Formalization incomplete, independent of the spec`: **4**

---

## 1. Three-Way Spec Fidelity Findings (`spec-fidelity-audit`)

### 1.1 Spec Gaps (Pass 1 & Pass 2)

1. **`Spec wrong in a claim, implementation correctly ignores it`** — `docs/draft-str4d-full-pq-privacy.md` (PQ-private key trees, F:211–213) requires consumers to reject a hybrid receiver whose `pk^X_d` encoding is invalid, whereas for Xiphos-768 every 992-byte string (960 bytes of 10-bit packed coefficients + 32-byte seed) is a valid Kopis-768 public key (`FINDINGS.md` F-04; `crates/xiphos-zcash/src/receiver.rs`). *Fix:* clarify in the draft that Xiphos-768 validates only the 992-byte length (no invalid 992-byte `pk^X_d` exists).
2. **`Spec incomplete, implementation or formalization fills it`** — `docs/draft-str4d-xiphos.md` (Key Generation, X:161–167) reuses Kopis's `DOMSEP_KGEXPAND = 0x01` on `sk || (ℓ as u8)` without forbidding reuse of a secret key between Kopis and Xiphos or stating that `mat_seed` must remain secret (`FINDINGS.md` F-01; proven formally in `Xiphos/Params.lean` and `Xiphos/Security/Unlinkability.lean`). *Fix:* assign a dedicated Xiphos key-expansion domain separator or explicitly mandate secret-key separation from Kopis and `mat_seed` confidentiality.
3. **`Spec incomplete, implementation or formalization fills it`** — `docs/draft-str4d-full-pq-privacy.md` (F:308–320) leaves `C^out` encrypting `pk_d || esk` without `m` and omits outgoing-viewing-key (OVK) recovery semantics, silently breaking sender wallet recovery (`FINDINGS.md` F-03; `crates/xiphos-zcash/src/ovk.rs`). *Fix:* either document that hybrid `C^out` cannot recover notes without out-of-band `m`, or specify and analyze an extended `C^out` format.
4. **`Spec incomplete, implementation or formalization fills it`** — `docs/draft-str4d-full-pq-privacy.md` (F:456–459, F:491–497) notes that a sender cannot verify consistency between `(d, pk_d)` and `pk^X_d`, but does not specify the consequence of a mismatched receiver (the payment lands on chain and the recipient silently rejects it at FO re-encryption; `FINDINGS.md` F-04; `Xiphos/Fixtures/Vectors.lean`). *Fix:* state the rejection behavior for mismatched receiver halves and include a `reject-after-note-decrypts` test vector.
5. **`Spec incomplete, implementation or formalization fills it`** — `docs/draft-str4d-xiphos.md` (X:340, `Security Analysis: TBD`) and `docs/draft-str4d-full-pq-privacy.md` (F:517–518) leave multi-key LWR sample growth (`768 M` for Xiphos-768, `1024 M` for Xiphos-1024 across `M` published diversified keys; `FINDINGS.md` U-06), QROM DFR crossover (`2^68` vs `2^82 * √2`), and deferred-validation CCA security unanalyzed; `Xiphos/Security/*` and `Xiphos/Capstones.lean` supply the classical-ROM and Multi-Sample MLWR security model. *Fix:* incorporate the security model, `M`-sample MLWR assumptions, and QROM DFR guidance into the Security Analysis section.
6. **`Spec incomplete, implementation or formalization fills it`** — `docs/draft-str4d-xiphos.md` (X:236–240, X:270–277) types `XiphosDecap`'s closure as returning `Result<(d, T), DecryptionError>` while simultaneously forbidding branching on `Result`, forcing implementations to invent a branch-free carrier (`ClosureOutput { ok: Choice, diversifier, value }` in `crates/xiphos/src/kem.rs` and `ctSelect`/`ctAnd` in `Xiphos/Spec.lean`). *Fix:* specify the constant-time closure return interface directly (success mask + always-present diversifier and value).
7. **`Spec incomplete, implementation or formalization fills it`** — Editorial completeness gaps in the drafts: `docs/draft-str4d-full-pq-privacy.md` contains an unfinished `TODO: Fill in missing paragraphs here.` (line 93), leaves V7 bundle variant IDs / compact-sync wire framing unassigned (F:447–448), and omits `reject-after-closure-success` test vectors (`FINDINGS.md` F-02, U-11). *Fix:* complete Motivation, assign wire framing, and publish independent test vectors including all six F-02 rejection classes.

### 1.2 Implementation Fidelity (Pass 2)

1. **`Implementation diverges from a correct spec`** — `ref/xiphos-zcash-prototype/crates/xiphos-zcash/src/note_encryption.rs` (`HybridIvk::try_decrypt`) runs non-constant-time early-exit `orchard` note parsing, AEAD tag branching, table-indexed Sinsemilla, and `pasta_curves` square roots inside the Xiphos closure (36 Valgrind taint sites in 111 call stacks, `FINDINGS.md` F-06), whereas `docs/draft-str4d-full-pq-privacy.md` (F:347–350) and `docs/draft-str4d-xiphos.md` (X:270–277) mandate constant-time failure accumulation inside the closure; `deferred.rs` (U-12) is an explicit out-of-spec experiment moving note checks after Xiphos acceptance. *Fix:* either specify the U-12 deferred check order in the draft (backed by Theorem 1 in `Xiphos/Security/Game12.lean`) or replace the closure's classical checks with constant-time primitives.
2. **`Implementation diverges from a correct spec`** — `ref/xiphos-zcash-prototype/` implements only Orchard/Ironwood (`protocol_id = 0x02`, `KDF^XOrchard`, `0xFFFB`/`0xFFFD`) and omits Sapling (`protocol_id = 0x01`, `KDF^XSapling`, `0xFFFA`/`0xFFFC`), Xiphos-1024, and batch decapsulation (`docs/draft-str4d-xiphos.md` X:295–336; `docs/draft-str4d-full-pq-privacy.md` F:172–291). *Fix:* implement or explicitly scope out Sapling, Xiphos-1024, and batch scheduling in a production implementation.

### 1.3 Formalization Gaps (Pass 3)

1. **`Formalization incomplete, independent of the spec`** — **Cross-hop adversary wiring boundary** (`Xiphos/Capstones.lean`): `xiphos768_rom_ind_cca2_u12_capstone` and `xiphos1024_rom_ind_cca2_u12_capstone` bundle the three proven stage inequalities (Game 0 → 1, Game 1 → 2 / U-12, Games 2 → 3 → 4) over three separate adversary parameters (`A01`, `A12`, `A2`) with algebraic sum `rom_dfr_hop_sum_eq`, rather than wiring one unified `CcaAdversary` through a single end-to-end `pmfDist` triangle inequality across all five games (honestly disclosed in `Xiphos/Capstones.lean` after `#19`). *Fix:* unify the Game 0 / Game 1 / Game 2 oracle-log interfaces so one `CcaAdversary` chains Games 0 → 1 → 2 → 3 → 4 directly.
2. **`Formalization incomplete, independent of the spec`** — **Model bridge between Kopis PKE and abstract KEM/MLWR layers**: `Xiphos/Kopis/PKE.lean` proves exact algebraic Kopis PKE correctness over `ZMod (2^k)[X]/(X^n+1)`, while `Xiphos/Spec.lean` (`XiphosPrimitives`), `Xiphos/Security/Model.lean` (`XiphosAlg`), and `Xiphos/Security/MLWR.lean` (`MKeyPkeScheme`) parameterize over abstract PKE operations without yet constructing a concrete `MKeyPkeScheme` / `XiphosAlg` instance from `Xiphos.Kopis.PKE` + byte serialization (`serialize_vec`/`deserialize_vec`) + CBD DFR (`2⁻¹³⁶` / `2⁻¹⁶⁵`). *Fix:* add an instantiation lemma proving Kopis `CompressToRt(v' - (m << 9))` satisfies `maskMsg_bijective` and wiring `Xiphos.Kopis.PKE` into `XiphosPrimitives` and `MKeyPkeScheme`.
3. **`Formalization incomplete, independent of the spec`** — **Classical ROM vs. superposition QROM**: all oracle-query security reductions (`Game01`, `Game12`, `Game234`, `Capstones`) live in the classical ROM (`Xiphos.Oracle.MultiOracleComp`), whereas `Xiphos/Security/QROMBounds.lean` formalizes only the algebraic comparison and numerical evaluation of published QROM FO DFR formulas (`8 * qH^2 * δ` vs `8 * qH * √δ`); superposition QROM / O2H / compressed-oracle semantics remain unformalized (honestly disclosed in `QROMBounds.lean` and `Capstones.lean`). *Fix:* formalize QROM O2H / compressed-oracle semantics if quantum-query oracle proofs are required in Lean.
4. **`Formalization incomplete, independent of the spec`** — **Prototype-to-Lean extraction and Zcash hybrid layer details**: there is no automated Rust-to-Lean equivalence bridge (e.g., Aeneas extraction) tying `ref/xiphos-zcash-prototype` or TurboSHAKE256/BLAKE2b/ChaCha20-Poly1305/Pallas/Sinsemilla to `Xiphos/Spec.lean`; `Xiphos/Fixtures/Vectors.lean` models the algebraic structure of Berik's vectors over a small `Nat` fixture model rather than bit-exact TurboSHAKE256 digests, and `Model.lean` abstracts `H_FO` to its second 32-byte half `T.FoRand` and folds public output context `(nf_old, cmx)` into `checkNote`. *Fix:* connect Aeneas-extracted Kopis/Xiphos functions or differential test harnesses if code-level extraction is desired.

---

## 2. Pass 3 Seven-Seam Walkthrough

1. **Definition seam:** Re-derived every Kopis and Xiphos formula independently from `docs/draft-str4d-xiphos.md` and `ref/xiphos-zcash-prototype/vendor/kopis/src/{consts,pke}.rs`. Verified exact match on:
   - Parameters: Xiphos-768 (`n=256, ℓ=3, q=2^13, p=2^10, T=2^4, μ=8, divLen=11, sk=32, pk=992, ct=1088`), Xiphos-1024 (`n=256, ℓ=4, q=2^13, p=2^10, T=2^6, μ=6, divLen=11, sk=32, pk=1312, ct=1472`).
   - Domain separators: Kopis `0x01..0x06`, Xiphos `0x51..0x54`, RFC 9861 range `0x01..0x7f`.
   - Kopis PKE rounding: `CompressToR10` (`(v + 4) >> 3`), `CompressToRt` (`(r + 4) >> (10 - t)` — adding `h1 = 4`, NOT `2^(10 - t - 1)`), and `DecodeMsg` (`(r + h2) >> 9` with `h2 = 2^8 - 2^(10 - t - 1) + 4`, evaluating to `228` for Xiphos-768 and `252` for Xiphos-1024), yielding exact cancellation `(v - cm10) + h2 = (m << 9) + 2^8 + pkeNoiseP` and sharp threshold `[-p/4, p/4)`.
   - Xiphos KEM: `XiphosExpandSecretKey`, `XiphosDerivePublicKey`, `XiphosEncap` (`r = b[32..64]`, discarding Kopis's `b[0..32]`, `k = H_ss(m, H_ct(ct))`), `XiphosDecap` (unconditional `H_fb(z, cth)` fallback, constant-time selection, non-short-circuiting `ctAnd innerOk (ct = cprime)`).
   - Batch decapsulation: all 3 reuse boundaries (`ExpandedSk`, `PreparedCt`, `TrialPhase1State` with `TrialId`).
   - U-12 deferred order: `Stage1` (`aeadDecrypt` + `XiphosDecap`) → `Stage2` (`checkNote`), preserving 3-outcome `U12Outcome := botStage1 | botStage2 | note`.
2. **Model bridge seam:** `Xiphos/Params.lean` bridges cleanly to `Xiphos/Kopis/Ring.lean`, `Xiphos/Kopis/PKE.lean`, `Xiphos/Spec.lean`, `Xiphos/Fixtures/Vectors.lean`, and `Xiphos/Capstones.lean` via explicit censused bridge equations (`xiphos768_param_literals`, `xiphos768_seed_card_eq`, `xiphos768_samples_eq`, etc.). Remaining unbridged seams (Kopis PKE → `XiphosAlg`/`MKeyPkeScheme`, single-adversary Game 0–4 wiring, Rust extraction) are logged in Section 1.3 and honestly documented in the modules (`#14`, `#19`).
3. **Instantiation seam:** Numeric bounds are instantiated at deployed Xiphos-768 and Xiphos-1024 parameters (`M = 10^6`, `2^256`, `δ = 2⁻¹³⁶` / `2⁻¹⁶⁵`, `qH = 2^48` / `2^64`, `qD = 2^32` / `2^40`) in `Xiphos/Capstones.lean` and `Xiphos/Security/QROMBounds.lean` with literal exponents proved by `norm_num` / arithmetic (zero `native_decide`).
4. **Assumed vs. proven seam:** Every external assumption is an explicit theorem hypothesis or explicit residual advantage term: Multi-Sample Decision-MLWR (`mlwrAdvantage`), AEAD IND-CPA (`aeadIndCpaAdvantage`) and integrity (`ε_aead`), Kopis honest DFR (`hDFR`) and ciphertext spreadness (`hSpread`), distinct published keys/hashes (`hinjPk`, `hinjPkh`), and `mat_seed` secrecy (F-01). No hidden axioms or silent preconditions.
5. **Scope seam:** Classical ROM reductions, algebraic PKE correctness, deterministic batch/U-12 equivalences, and algebraic QROM formula evaluations are clearly scoped; constant-time hardware execution, concrete byte serialization, superposition QROM, and Rust extraction are explicitly out of scope and documented as such.
6. **Trusted base seam:** Inspected `Xiphos/TrustBoundary.lean` (135 direct `assert_axioms` / `assert_computable` pins: 96 `assert_axioms` + 39 `assert_computable`, all fully qualified) and `Xiphos/CensusCheck.lean` (`assert_endpoint_census`). Zero `sorry`, zero bespoke `axiom`, zero `native_decide`, zero `@[csimp]`, zero `@[extern]`/`@[implemented_by]`/`unsafe`/`partial`/`opaque`, zero `set_option linter.* false`, zero structure field defaults. All 44 semantic endpoints (`_prob_le`, `_error_bound`, `_finite_security`, `_capstone`) are directly pinned. Every reduction producer `def` is pinned `assert_computable` (either pure or `+choice` where `Classical.choice` enters only through erased `Prop`/`Fintype`/`Nonempty` fields).
7. **Vacuity & break-event fabrication seam:**
   - **Six independent mutation tests** executed in temporary `/tmp/xiphos-mutation-check` (read-only on repo, cleaned up afterwards) — **6/6 failed as expected**:
     1. Mutating `DOMSEP_DIVERSIFY := 0x01` in `Xiphos/Params.lean` failed `allDomSeps_nodup` and `xiphosDomSeps_disjoint_kopisDomSeps`.
     2. Mutating `pkeDecrypt` (`v + cmP` instead of `v - cmP`) in `Xiphos/Kopis/PKE.lean` failed `pkeDecrypt_pkeEncrypt_eq_of_noiseP_bounds`.
     3. Skipping FO re-encryption check (`let accept := innerOk`) in `Xiphos/Spec.lean` failed `xiphosDecap_eq_some_iff`.
     4. Skipping Stage-1 FO check in `Xiphos/U12.lean` (`DeferredOrderStage1` bypassing `XiphosDecap`) failed `deferredOrderStage1_eq_ok_iff`.
     5. Mutating `768000000` → `768000001` in `Xiphos/Capstones.lean` failed `xiphos768_samples_eq`.
     6. Tightening `2^-86` → `2^-88` in `Xiphos/Capstones.lean` failed `xiphos768_finite_security`.
   - **Non-vacuity / satisfiability witnesses checked:** `pkeDecrypt_pkeEncrypt_zero_secrets` witnesses Kopis PKE correctness unconditionally; `fixturePrimitives`/`fixtureNoteLayer` witness all F-02, F-04, honest, closure-fail, and U-12 `botStage2` scenarios constructively.
   - **Break-event fabrication check** executed in `/tmp/xiphos-mutation-check/BreakNonFab.lean` — **PASSED**: proved `IsEmpty` on empty query list `[]` for `Game01Break`, `Game23Break`, `Game23KdfBreak`, `TableDisagreement`, `Collision`, and for `Game12Break` under any non-accepting AEAD (`∀ k, aeadDecrypt k ct = none`). No degenerate witness can inhabit any break structure.

---

## 3. Coverage Map (Per Spec Claim)

| Claim / Requirement | Lean Proof | Rust Prototype Test | Coverage | Notes |
|---|---|---|---|---|
| Xiphos-768 / 1024 parameter sets & wire sizes (`32/992/1088`, `32/1312/1472`) | `Xiphos/Params.lean`, `Fixtures/Vectors.lean`, `Capstones.lean` | `crates/xiphos/src/kem.rs` (`const _` asserts), `vectors.rs` | **Both** | Prototype covers Xiphos-768 only; Lean covers both 768 and 1024 |
| Domain separators (`0x01..0x06`, `0x51..0x54`) disjoint & RFC 9861 valid | `Xiphos/Params.lean` (`allDomSeps_valid`, `allDomSeps_nodup`) | `crates/xiphos/src/lib.rs` (`domain_separators_are_disjoint_and_valid`) | **Both** | Verified by kernel `decide` (no `native_decide`) |
| Finding F-01: Kopis/Xiphos `DOMSEP_KGEXPAND` collision & linkability | `Params.lean` (`f01_*`), `Unlinkability.lean` (`f01_leaked_matSeed_links_keys`) | `crates/xiphos/tests/f01_kopis_key_reuse.rs` | **Both** | Lean also proves distinct separator eliminates collision |
| Kopis PKE algebraic correctness (`CompressToR10`, `CompressToRt`, `DecodeMsg`) | `Kopis/Ring.lean`, `Kopis/PKE.lean` (`pkeDecrypt_pkeEncrypt_*`) | `vendor/kopis/src/pke.rs` (`encryption_correctness`) | **Both** | Lean proves exact `[-p/4, p/4)` & `[-q/4, q/4)` bounds + zero-secret witness |
| Kopis byte packing (`serialize_vec`/`deserialize_vec`) & CBD DFR (`2⁻¹³⁶`, `2⁻¹⁶⁵`) | — (assumed via `hDFR`) | `vendor/kopis/src/arithmetic/plain_arith.rs`, `sample.rs` | **Test** | Out of Lean scope (explicitly disclosed) |
| Xiphos KEM functional correctness (`XiphosDecap ∘ XiphosEncap`) | `Spec.lean` (`xiphosDecap_xiphosEncap_eq`) | `crates/xiphos/tests/xiphos.rs`, `vectors.rs` | **Both** | Abstract primitives in Lean; concrete Kopis-768 in Rust |
| Xiphos fallback path executes unconditionally on closure `Err` | `Spec.lean` (`xiphosDecapTrace_fallback_on_err`) | `crates/xiphos-ct` (Valgrind CT harness on Xiphos KEM) | **Both** | Lean models functional trace; Valgrind tests x86-64 CT |
| F-02 / F-04 FO re-encryption rejection (6 `reject-after-closure-success` + `note-after-decrypt-0`) | `Spec.lean` (`xiphosDecap_rejects_*`), `Fixtures/Vectors.lean` | `crates/xiphos-vectors/tests/vectors.rs`, `hybrid_notes.rs` | **Both** | Lean proves universal contrast + concrete constructive model |
| Batch decapsulation: 3 reuse boundaries, scalar equivalence, cross-trial isolation | `Batch.lean` (`batchDecap_eq_scalar_xiphosDecap`, `batch_cross_trial_isolation`) | — (not implemented in prototype) | **Proof** | Prototype does not implement batch scheduling |
| Berik U-12 deferred check equivalence & Stage-1 FO validity invariant | `U12.lean` (`deferredOrder_toResult_eq_draftedOrder`, `deferredOrder_stage2_iff_fo_valid`) | `crates/xiphos-zcash/tests/{deferred,diff_orders}.rs` (200k outputs) | **Both** | Exact functional & Stage-1 characterization |
| Theorem 1: U-12 Zero-`s` leakage with exposed classical `ivk_c` (classical ROM) | `Game12.lean` (`u12_zero_s_leakage_prob_le`), `Capstones.lean` | — (security theorem, not unit-testable) | **Proof** | Secret-free simulator `compileCcaGame2` takes no `s` |
| Diversified PK unlinkability (`M`-key & 3-key draft, one-shot MLWR, 0 factor-of-`M` loss) | `Unlinkability.lean` (`diversified_pk_unlinkability_prob_le`), `Capstones.lean` | — (security theorem) | **Proof** | Conditional on `mat_seed` secrecy & Multi-Sample MLWR |
| Classical-ROM IND-CCA2 + U-12 per-hop reductions (Games 0→1, 1→2, 2→3→4, one-shot MLWR) | `Game01.lean`, `Game12.lean`, `MLWR.lean`, `Game234.lean`, `Capstones.lean` | — (security theorem) | **Proof** | Per-hop bundled in `Capstones.lean`; end-to-end wiring open |
| QROM DFR algebraic crossover (`2⁶⁸` / `2⁸²·√2`) & numerical evaluations | `QROMBounds.lean`, `Capstones.lean` | — | **Proof** | Algebraic formula evaluation only; superposition QROM unformalized |
| Zcash hybrid Orchard/Ironwood `ivk^X`, receiver, `KDF^XOrchard`, UA, compact sizes | `Fixtures/Vectors.lean` (size/typecode constants only) | `crates/xiphos-zcash/tests/*`, `vectors/hybrid-orchard.json` | **Test** | Concrete BLAKE2b/Pallas/ChaCha20-Poly1305/Sinsemilla tested in Rust |
| Zcash hybrid Sapling integration (`0x01`, `KDF^XSapling`, `0xFFFA`/`0xFFFC`) | `Fixtures/Vectors.lean` (`0xFFFA`/`0xFFFC` constants only) | — (`PROTOCOL_ID_SAPLING` constant only) | **Neither** | Sapling integration unimplemented & unformalized |
| Constant-time note-decryption closure in drafted order (F:347–350) | — | `crates/xiphos-ct` (fails on `orchard`: 36 taint sites, F-06) | **Neither** | Prototype diverges; U-12 deferred order passes Valgrind CT |

---

## 4. `fv-preflight` Per-File Audit Table

### 4.1 Independent CI Gate Results (Re-run After `#19`)

| Gate | Command | Result |
|---|---|---|
| Default-target build | `lake build --wfail` (`Xiphos`, `MetaCheck`, `CensusCheck`) | **PASS** (3073 jobs, 0 warnings, 0 errors) |
| Endpoint census | `bash scripts/check_endpoint_census.sh` | **PASS** (`44 endpoint declaration(s), all pinned.`) |
| `@[csimp]` census | `bash scripts/check_csimp_census.sh` | **PASS** (`0 csimp declaration(s), all covered.`) |
| No umbrella imports | `bash scripts/check_no_umbrella_imports.sh` | **PASS** (0 violations) |
| Build coverage | `bash scripts/check_build_coverage.sh` | **PASS** (`3 target(s)` match CI; `26 module(s), all covered`) |

### 4.2 Per-File `fv-preflight` & `proof-comment-style` Verdicts

| Module | `fv-preflight` Verdict | Trust / Computability / Break Check | `proof-comment-style` Verdict |
|---|---|---|---|
| `Xiphos/Oracle/Comp.lean` | **Compliant** (baseline) | Standard axioms; `Collision`/`ProjCollision` non-fabricable | **Compliant** (all declarations documented, concise map) |
| `Xiphos/Oracle/Random.lean` | **Compliant** (baseline) | 6 `_prob_le` endpoints pinned; `noncomputable` proof-side only | **Compliant** (all declarations documented, 0 red flags) |
| `Xiphos/Params.lean` | **Compliant** | 7 `assert_axioms` pins; `decide` only; 0 defaults; F-01 lemmas | **Compliant** (all 46 decls + fields documented, ≤4 lines each) |
| `Xiphos/Kopis/Ring.lean` | **Compliant** | 3 `assert_axioms` pins; exact Kopis rounding; 0 `noncomputable` | **Compliant** (all decls documented, clear `##` sections, 0 red flags) |
| `Xiphos/Kopis/PKE.lean` | **Compliant** | 7 `assert_axioms` + 3 `assert_computable +choice`; non-vacuity witness | **Compliant** (all decls documented, scope boundary stated) |
| `Xiphos/Spec.lean` | **Compliant** | 7 `assert_computable` (pure) + 8 `assert_axioms`; 0 defaults | **Compliant** (all decls documented, en-dash `Fujisaki–Okamoto`) |
| `Xiphos/Batch.lean` | **Compliant** | 4 `assert_computable` (pure) + 4 `assert_axioms`; 3 reuse boundaries | **Compliant** (all decls documented, concise milestones) |
| `Xiphos/U12.lean` | **Compliant** | 4 `assert_computable` (pure) + 5 `assert_axioms`; exact Stage-1 iff | **Compliant** (all decls documented, scope boundary stated) |
| `Xiphos/Security/Model.lean` | **Compliant** | Pure defs/types; exposes `ivkC`; surgical imports; 0 defaults | **Compliant** (all decls documented, clean module map) |
| `Xiphos/Security/Game01.lean` | **Compliant** | 5 `assert_axioms` + `game01Reduction` (`assert_computable +choice`); `Game01Break` non-fabricable | **Compliant** (all decls documented, 0 red flags) |
| `Xiphos/Security/Game12.lean` | **Compliant** | 9 `assert_axioms` + 4 `assert_computable +choice`; `Game12Break` non-fabricable; zero-`s` simulator | **Compliant** (all decls documented, 0 red flags) |
| `Xiphos/Security/MLWR.lean` | **Compliant** | 3 `assert_axioms` + 3 `assert_computable` (pure); one-shot tight `M`-block MLWR | **Compliant** (all decls documented, route map + residual section) |
| `Xiphos/Security/Game234.lean` | **Fixed (`#14`), now compliant** | 6 `assert_axioms` + 1 pure + 4 `+choice` `assert_computable`; `Game23Break`/`Game23KdfBreak` non-fabricable | **Fixed (`#14`), now compliant** (removed stale `game34_guess_hop_prob_le`, clarified `encSecretDist = uniform T.FoRand`) |
| `Xiphos/Security/Unlinkability.lean` | **Compliant** | 6 `assert_axioms` + 4 `assert_computable` (pure); F-01 counterexample + `mat_seed` bound | **Compliant** (all decls documented, F-01 precondition up front) |
| `Xiphos/Security/QROMBounds.lean` | **Compliant** | 7 `assert_axioms` (`_error_bound`); `norm_num` only; QROM boundary explicit | **Compliant** (all decls documented, ePrint HTML citations per §5) |
| `Xiphos/Fixtures/Vectors.lean` | **Compliant** | 3 `assert_axioms` + 4 `assert_computable` (pure); constructive `rfl` proofs | **Compliant** (all decls documented, scope boundary explicit) |
| `Xiphos/Capstones.lean` | **Fixed (`#19`), now compliant** | 17 `assert_axioms` (9 bridges + 8 capstones/finite-security); dead imports removed | **Fixed (`#19`), now compliant** (tightened bundled-per-hop claim & explicit cross-hop wiring boundary) |
| `Xiphos.lean` | **Compliant** | Exports all 18 library modules cleanly; no declarations | **Compliant** (root module) |
| `Xiphos/TrustBoundary.lean` | **Compliant** | 135 direct fully-qualified pins (96 `assert_axioms` + 39 `assert_computable`); 0 `+native`; 0 `sorry`; covers all 44 endpoints | **Compliant** (concise header map) |

**Mechanical `proof-comment-style` checks across all library modules (`Xiphos/`, excluding `Xiphos/Meta/Tests/`):**
- Missing declaration docstrings (`theorem`/`lemma`/`def`/`abbrev`/`structure`/`inductive`): **0**.
- Red-flag grep (`§[0-9]`, `Step [0-9]`, stale process prose, unspaced em-dashes, `Fiat-Shamir`, coined-term chains): **0 hits**.
- All planned fixes (`#13` → `#14` on `Game234.lean`, `#17` → `#19` on `Capstones.lean`) re-read and verified landed.

---

## 5. Positive Labels & Unchecked Surface

- **Implementation faithfully implements the spec** on the standalone Xiphos-768 KEM (`crates/xiphos/src/kem.rs` and `lib.rs` — key expansion, diversified key derivation, encapsulation, unconditional fallback and FO re-encryption decapsulation, and Valgrind CT cleanliness on Xiphos KEM itself) and on the Zcash hybrid Orchard/Ironwood key derivation, receiver encoding, `KDF^XOrchard`, and encryption formulas (`crates/xiphos-zcash/src/{keys,receiver,kdf,note_encryption}.rs`, modulo the F-06 closure CT divergence noted in Section 1.2).
- **Formalization faithfully follows the spec** across all 15 new Lean modules (`Xiphos/Params.lean`, `Kopis/{Ring,PKE}.lean`, `Spec.lean`, `Batch.lean`, `U12.lean`, `Security/{Model,Game01,Game12,MLWR,Game234,Unlinkability,QROMBounds}.lean`, `Fixtures/Vectors.lean`, `Capstones.lean`), with zero `sorry`, zero bespoke axioms, zero `native_decide`, zero `@[csimp]`, non-fabricable break structures, 6/6 passing mutation tests, and honest prose matching the proof terms.

**Claims not checked by this audit:**
- Concrete Rust test execution (`cargo test`, `make ct`, `make bench`) and vendored `kopis` AVX2/NEON assembly backends were inspected statically in source/measurements rather than re-executed under Cargo/Valgrind in this environment.
- External C2SP `kopis@v1.0.0` specification text was cross-checked via the vendored `ref/xiphos-zcash-prototype/vendor/kopis/` implementation and comments rather than fetched over the network.
- Independent cryptanalytic hardness of Multi-Sample Decision-MLWR at `768,000,000` / `1,024,000,000` samples and concrete Kopis CBD DFR estimates (`2⁻¹³⁶` / `2⁻¹⁶⁵`) are external assumptions outside the Lean proof.
