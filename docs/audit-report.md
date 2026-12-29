# Xiphos Formal Verification Audit Report (Wave 1 + Wave 2 + Wave 3 + Wave 4A)

**Latest branch audited:** `helium-elegance` (Wave 4A elegance & simplification pass on top of base commit `82374de`; Wave 3 baseline `fe4b6937ca040fb7e91e69c096b84149372e3da4` integrating all 4 Wave 3 Lean modules and `scripts/check_rust_vectors.py` on top of Wave 2 baseline `bc35531` and Wave 1 baseline `c5ef4ab`; upstream draft spec pinned to `zcash/zips` PR #1499 commit `b31d2534e9d2c3deb490affe4e124398962ae8bf`, `docs/draft-str4d-xiphos.md`, `docs/draft-str4d-full-pq-privacy.md`, and `ref/xiphos-zcash-prototype/` commit `e990d6431d3440000370705faacd64a818bf05f7`).

**Historical Wave 4A lead verdict (superseded by §11, §12, and §13 / [wave10-status.md](wave10-status.md)):** **Spec incomplete (and wrong in one encoding-rejection claim, machine-checked in Lean); prototype implementation faithful on Xiphos-768 KEM but diverges on draft note-closure constant-time requirements and omits Sapling; Lean formalization (42 default-target modules / 38 non-test modules / 29,194 LOC after Wave 4A vs. 37,913 LOC at `82374de`, −23.0% / 1,088 theorems & lemmas / 813 defs & structures) faithfully models Xiphos, Kopis PKE, bit-packing serialization, Kopis-to-Xiphos/MLWR bridge, CBD min-entropy/spread, discrete Chernoff/MGF CBD DFR bounds under the explicit independent-uniform rounding-error model, bit-exact Rust differential vectors, Batch, U-12, unified single-adversary classical-ROM IND-CCA2+U-12, and interactive 7-oracle Hilbert-space QROM (O2H, Zhandry/CFHL21/DFMS22 compressed oracle, deferred-measurement purification, unified `OracleRouter` single/two-oracle folding, adaptive `q_D`-round classical-oracle telescoping, HHM22+DFMS22 Closure-FO) with explicit residual and Hop 1→2 bridge boundaries; `docs/xiphos-security-analysis.md` matches all 80 cited `Xiphos.*` declarations with zero overclaiming; trusted base fully disclosed (standard Lean axioms only, 493 direct TrustBoundary pins unchanged, 0 pruned, 152/152 endpoints pinned, 0 `sorry`, 0 bespoke `axiom`, 0 `native_decide` in library proofs, 0 `@[csimp]`, 6/6 CI gates passing, 39/39 cumulative mutation tests caught including 15/15 fresh Wave 4A tests, and 0 missing public docstrings — including all 493 pinned declarations; 80 private helpers remain without immediately preceding docstrings, noted in Section 6.5).**

**Tag counts (spec wrong vs. spec incomplete kept separate):**
- `Spec wrong, implementation follows it`: **0**
- `Spec wrong in a claim, implementation correctly ignores it`: **1**
- `Implementation diverges from a correct spec`: **2**
- `Formalization vacuous`: **0**
- `Formalization proves a different statement`: **0**
- `Spec underdetermines acceptance`: **0**
- `Spec incomplete, implementation or formalization fills it`: **6**
- `Formalization incomplete, independent of the spec`: **2** *(narrowed again in Wave 3: §1.3.1 interactive 7-oracle lifting is closed on Hops 0→1, 2→3, 3→4, Game 4 AEAD, Unlinkability, compressed-oracle collision/extraction lifts, and `q_D`-round telescoping, leaving only the multi-round Hop 1→2 `InteractiveClosureFoBridge` and fixed-`baseTables` MLWR-direct Game 0 framing; §1.3.2 now includes machine-checked Chernoff CBD DFR bounds and bit-exact Rust differential vectors, leaving only automated Rust-to-Lean extraction, concrete symmetric/Zcash primitives, and exact correlated-error DFR convolution)*

---

## 1. Three-Way Spec Fidelity Findings (`spec-fidelity-audit`)

### 1.1 Spec Gaps (Pass 1 & Pass 2)

1. **`Spec wrong in a claim, implementation correctly ignores it`** — `docs/draft-str4d-full-pq-privacy.md` (PQ-private key trees, F:211–213) requires consumers to reject a hybrid receiver whose `pk^X_d` encoding is invalid, whereas for Xiphos-768 every 992-byte string (960 bytes of 10-bit packed coefficients + 32-byte seed) is a valid Kopis-768 public key (`FINDINGS.md` F-04; `crates/xiphos-zcash/src/receiver.rs`), machine-checked in Lean by `Xiphos.Kopis.kopis768_every_992_byte_pk_valid` and `Xiphos.Kopis.kopis1024_every_1312_byte_pk_valid` (`Xiphos/Kopis/Serialize.lean`). *Fix:* clarify in the draft that Xiphos-768 / Xiphos-1024 validate only the 992-byte / 1312-byte length (no invalid encoding exists).
2. **`Spec incomplete, implementation or formalization fills it`** — `docs/draft-str4d-xiphos.md` (Key Generation, X:161–167) reuses Kopis's `DOMSEP_KGEXPAND = 0x01` on `sk || (ℓ as u8)` without forbidding reuse of a secret key between Kopis and Xiphos or stating that `mat_seed` must remain secret (`FINDINGS.md` F-01; proven formally in `Xiphos/Params.lean` and `Xiphos/Security/Unlinkability.lean`). *Fix:* assign a dedicated Xiphos key-expansion domain separator or explicitly mandate secret-key separation from Kopis and `mat_seed` confidentiality.
3. **`Spec incomplete, implementation or formalization fills it`** — `docs/draft-str4d-full-pq-privacy.md` (F:308–320) leaves `C^out` encrypting `pk_d || esk` without `m` and omits outgoing-viewing-key (OVK) recovery semantics, silently breaking sender wallet recovery (`FINDINGS.md` F-03; `crates/xiphos-zcash/src/ovk.rs`). *Fix:* either document that hybrid `C^out` cannot recover notes without out-of-band `m`, or specify and analyze an extended `C^out` format.
4. **`Spec incomplete, implementation or formalization fills it`** — `docs/draft-str4d-full-pq-privacy.md` (F:456–459, F:491–497) notes that a sender cannot verify consistency between `(d, pk_d)` and `pk^X_d`, but does not specify the consequence of a mismatched receiver (the payment lands on chain and the recipient silently rejects it at FO re-encryption; `FINDINGS.md` F-04; `Xiphos/Fixtures/Vectors.lean`). *Fix:* state the rejection behavior for mismatched receiver halves and include a `reject-after-note-decrypts` test vector.
5. **`Spec incomplete, implementation or formalization fills it`** — `docs/draft-str4d-xiphos.md` (X:340, `Security Analysis: TBD`) and `docs/draft-str4d-full-pq-privacy.md` (F:517–518) leave multi-key LWR sample growth (`768 M` / `1024 M`), Kopis CBD DFR bounds, QROM DFR crossover (`2^68` vs `2^82 * √2`) and interactive HHM22+DFMS22 non-generic QROM analysis, and deferred-validation CCA security unanalyzed. `docs/xiphos-security-analysis.md` provides a drop-in publication-grade `# Security Analysis` section backed by `Xiphos/Security/*`, `Xiphos/Kopis/*`, `Xiphos/Fixtures/*`, and `Xiphos/QROM/*`. *Fix:* adopt `docs/xiphos-security-analysis.md` into `draft-str4d-xiphos.md`.
6. **`Spec incomplete, implementation or formalization fills it`** — `docs/draft-str4d-xiphos.md` (X:236–240, X:270–277) types `XiphosDecap`'s closure as returning `Result<(d, T), DecryptionError>` while simultaneously forbidding branching on `Result`, forcing implementations to invent a branch-free carrier (`ClosureOutput { ok: Choice, diversifier, value }` in `crates/xiphos/src/kem.rs` and `ctSelect`/`ctAnd` in `Xiphos/Spec.lean`). *Fix:* specify the constant-time closure return interface directly (success mask + always-present diversifier and value).
7. **`Spec incomplete, implementation or formalization fills it`** — Editorial completeness gaps in the drafts: `docs/draft-str4d-full-pq-privacy.md` contains an unfinished `TODO: Fill in missing paragraphs here.` (line 93), leaves V7 bundle variant IDs / compact-sync wire framing unassigned (F:447–448), and omits `reject-after-closure-success` test vectors (`FINDINGS.md` F-02, U-11). *Fix:* complete Motivation, assign wire framing, and publish independent test vectors including all six F-02 rejection classes.

### 1.2 Implementation Fidelity (Pass 2)

1. **`Implementation diverges from a correct spec`** — `ref/xiphos-zcash-prototype/crates/xiphos-zcash/src/note_encryption.rs` (`HybridIvk::try_decrypt`) runs non-constant-time early-exit `orchard` note parsing, AEAD tag branching, table-indexed Sinsemilla, and `pasta_curves` square roots inside the Xiphos closure (36 Valgrind taint sites in 111 call stacks, `FINDINGS.md` F-06), whereas `docs/draft-str4d-full-pq-privacy.md` (F:347–350) and `docs/draft-str4d-xiphos.md` (X:270–277) mandate constant-time failure accumulation inside the closure; `deferred.rs` (U-12) is an explicit out-of-spec experiment moving note checks after Xiphos acceptance. *Fix:* adopt the U-12 deferred check order in the draft (backed by Theorem 1 in `Xiphos/Security/Game12.lean`, `Xiphos/Security/UnifiedROM.lean`, `Xiphos/QROM/XiphosQROM.lean`, and `Xiphos/QROM/InteractiveQROM.lean`) or replace the closure's classical checks with constant-time primitives.
2. **`Implementation diverges from a correct spec`** — `ref/xiphos-zcash-prototype/` implements only Orchard/Ironwood (`protocol_id = 0x02`, `KDF^XOrchard`, `0xFFFB`/`0xFFFD`) and omits Sapling (`protocol_id = 0x01`, `KDF^XSapling`, `0xFFFA`/`0xFFFC`), Xiphos-1024, and batch decapsulation (`docs/draft-str4d-xiphos.md` X:295–336; `docs/draft-str4d-full-pq-privacy.md` F:172–291). *Fix:* implement or explicitly scope out Sapling, Xiphos-1024, and batch scheduling in a production implementation.

### 1.3 Formalization Gaps (Pass 3 — Wave 1, Wave 2, and Wave 3 Closures)

- **CLOSED (Wave 1 §1.3.1 — Cross-hop adversary wiring boundary):** Closed by `Xiphos/Security/UnifiedROM.lean` (single adaptive `UnifiedCcaAdversary` across Games 0→4 with one-ciphertext AEAD INT-CTXT hop).
- **CLOSED (Wave 1 §1.3.2 — Model bridge between Kopis PKE and abstract KEM/MLWR layers):** Closed by `Xiphos/Kopis/{Serialize,Spread,Bridge}.lean` (exact bit-packing bijections, `kopis_maskMsg_bijective`, concrete `kopisMKeyPkeScheme` and `kopisXiphosPrimitives`, CBD min-entropy, and LWR-to-spread reduction).
- **SUBSTANTIALLY NARROWED IN WAVE 3 (Wave 2 §1.3.1 — Interactive 7-oracle quantum-classical lifting):** `Xiphos/QROM/MultiOracle.lean` and `Xiphos/QROM/InteractiveQROM.lean` now formalize an explicit 7-oracle interactive quantum-classical adversary (`InteractiveQAlg` / `InteractiveXiphosQAdv` / `InteractiveUnlinkQAdv`) with deferred-measurement purification (`measProb_purified_eq_interactiveProb`), exact single-oracle and two-oracle unitary folding (`projectToSingleOracle`, `projectToTwoOracles`), lifted O2H and compressed-oracle theorems, and exact `q_D`-round adaptive classical-oracle hybrid telescoping (`multi_round_hybrid_telescope_prob_le`, `hybrid_step_le_roundDisagreeProb`, `interactive_u12_multi_round_break_prob_le`), discharging Hops 0→1, 2→3, 3→4, Game 4 AEAD, and Unlinkability from **ONE** interactive adversary with **zero unproved lift hypotheses**.
- **SUBSTANTIALLY NARROWED IN WAVE 3 (Wave 2 §1.3.2 — CBD DFR and Rust differential verification):** `Xiphos/Kopis/DFR.lean` proves discrete Markov/Chernoff/MGF inequalities and machine-checked Kopis-768 (`≤ 2⁻¹³⁹` single-coeff / `≤ 2⁻¹³¹` 256-coeff union) and Kopis-1024 (`≤ 2⁻¹⁶⁷` / `≤ 2⁻¹⁵⁹`) DFR bounds matching `Ring.lean`/`PKE.lean` under the explicit independent-uniform rounding-error model (without assuming coordinate independence), and `Xiphos/Fixtures/RustVectors.lean` + `scripts/check_rust_vectors.py` verify bit-exact differential agreement (zero `native_decide`) against `vendor/kopis` and `vectors/xiphos768.json` (plus concrete non-zero `(n = 256, ℓ = 3)` `kopis768XiphosPrimitives` non-vacuity).

Remaining open formalization gaps:

1. **`Formalization incomplete, independent of the spec`** — **Residual multi-round Hop 1 → 2 interactive QROM bridge (`Xiphos.QROM.InteractiveClosureFoBridge`)**: in `Xiphos/QROM/InteractiveQROM.lean`, Hops 0→1, 2→3, 3→4, Game 4 AEAD, and Unlinkability are discharged with zero unproved lift hypotheses (over fixed `baseTables` and MLWR-sampled `(instK, instC)`), and Hop 1→2 lifts Zhandry `H_ct`/`H_pk` collisions (`interactive_hct_hpk_collision_prob_le`), per-round DFMS22 extraction disturbance (`interactive_fo_extract_disturbance_error_bound`), and `q_D`-round adaptive classical-oracle telescoping (`interactive_u12_multi_round_break_prob_le`). What remains explicitly factored out in `InteractiveClosureFoBridge` is combining those pieces inside a compressed-oracle interactive Game 1→2 state machine to derive the three multi-round hybrid inequalities (`hCollStep`, `hExtStep`, `hFfpStep`), and deriving `E.gameRealSampleDist`'s MLWR sampling from `pkeEncrypt (H_FO(m*, pkh*))` in Game 0. *Fix:* formalize a simultaneously compressed-oracle (`H_ct`, `H_pk`, `H_FO`) multi-round interactive Game 1→2 state machine if full Hop 1→2 internal discharge is desired.
2. **`Formalization incomplete, independent of the spec`** — **Automated Rust-to-Lean extraction, concrete symmetric/Zcash primitives, and exact correlated-error DFR convolution**: `RustVectors.lean` + `scripts/check_rust_vectors.py` provide bit-exact differential checks on Kopis arithmetic, codecs, and PKE, and `DFR.lean` proves Chernoff DFR bounds (`2⁻¹³¹` / `2⁻¹⁵⁹`) under the explicit independent-uniform rounding-error model (`hmarg`), but there is still no automated Rust-to-Lean extraction (e.g., Aeneas) for `ref/xiphos-zcash-prototype` or TurboSHAKE256/BLAKE2b/ChaCha20-Poly1305/Pallas/Sinsemilla; exact lattice-correlated rounding-error DFR convolution (`2⁻¹³⁶` / `2⁻¹⁶⁵`) remains an external parameter (`hDFR`); and `Model.lean` abstracts `H_FO` to its second 32-byte half `T.FoRand` and folds `(nf_old, cmx)` into `checkNote`. *Fix:* connect Aeneas-extracted Kopis/Xiphos functions and exact convolution/correlation analysis if code-level extraction is desired.

---

## 2. Pass 3 Seven-Seam Walkthrough (Wave 1 + Wave 2 + Wave 3)

1. **Definition seam:** Independently re-derived every Wave 1, Wave 2, and Wave 3 definition from the drafts, Rust sources, and referenced papers:
   - **Wave 1 core & Wave 2 Kopis/UnifiedROM/QROM kernel:** Parameters, RFC 9861 domain separators, Kopis rounding (`h1 = 4`, `h2 = 228/252`), Xiphos KEM, Batch (3 reuse boundaries), U-12, bit-packing serialization matching `vendor/kopis/src/ser.rs`, `CBD_μ` min-entropy (`>1436`/`>1718` bits) & LWR-to-spread, unified single-adversary Classical-ROM Games 0→4, finite-dimensional Hilbert-space O2H / Walsh–Hadamard / Zhandry+CFHL21+DFMS22 compressed oracle, and HHM22+DFMS22 Closure-FO + omitted-`pkh_d` binding.
   - **Wave 3 Interactive Multi-Oracle QROM (`MultiOracle.lean`, `InteractiveQROM.lean`):** Verified `InteractiveQAlg` genuinely models all 7 `XiphosOracleId` superposition XOR oracles + `q_D` adaptive classical decryption-oracle rounds conditioned on the full `Transcript Q Resp r` (with total mass conservation `sum_norm_sq_branchStateAux = 1`); verified deferred-measurement purification (`recordQueryUnitary`, `ctrlBlockUnitary`, `measProb_purified_eq_interactiveProb`) and exact unitary folding (`projectToSingleOracle`, `projectToTwoOracles`) preserve state evolution identically with zero vacuous assumptions and exact query counts (`totalQueryCount A.sched i` and `q₁ + q₂`); verified `hybridClassicalOracle` (`k.val < r.val`, `0` = `O_real`, `Fin.last qD` = `O_sim`) and `multi_round_hybrid_telescope_prob_le` have exact `Fin qD` indices with zero off-by-one and exact per-round cancellation (`hybrid_step_le_roundDisagreeProb`); verified `buildQromGame01Data`, `buildQromGame23Data`, `buildQromGame34Data`, `buildInteractiveAeadAdv`, and `buildQromUnlinkabilityGame` inhabit every Wave 2 `Qrom*` structure directly from ONE `InteractiveXiphosQAdv` / `InteractiveUnlinkQAdv`, with `InteractiveClosureFoBridge` honestly isolating the residual multi-round Hop 1→2 inequalities.
   - **Wave 3 Kopis CBD DFR (`Xiphos/Kopis/DFR.lean`):** Independently re-derived `markov_prob_le`, `chernoff_mgf_{upper,lower,two_sided}_prob_le`, rational-base `zpow` specialization (`t = Real.log r`), `roundErrRpVal` (`[-3, 4]`, matching `Ring.compressToRpErr` by `rfl`), `roundErrRtVal` (`[-32, 31]` / `[-8, 7]`, matching `Ring.compressToRTErr` by `rfl`), `CBD_μ` symmetry (`prodTerm_mgf_neg`), `kopisNoiseQExceeds` (exact negation of `PKE.pkeDecrypt_pkeEncrypt_eq_of_noiseQ_bounds`), and geometric-series `e_cm` bounds; independently confirmed every rational MGF and Chernoff figure in Python (`exact_mgf(8, 31/28) = 1.059861... ≤ 1.05987`, `log2(bound_768) = -139.0158 ≤ -139`, 256-coeff union `≤ 2⁻¹³¹`; `exact_mgf(6, 9/8) = 1.060039... ≤ 1.0601`, `log2(bound_1024) = -167.6217 ≤ -167`, 256-coeff union `≤ 2⁻¹⁵⁹`); audited and fixed ePrint 2026/2268 title (`#52` → `#53`); confirmed the independent-uniform rounding-error model and Chernoff-vs-convolution gap are disclosed explicitly.
   - **Wave 3 Rust Differential Vectors (`Xiphos/Fixtures/RustVectors.lean`, `scripts/check_rust_vectors.py`):** Verified `vectors/xiphos768.json` SHA-256 (`a81e00db0d3b33c5ea32dbc3b1887545ec8dfc0a02e4e164609363363cae87b7`) via `shasum -a 256`, cross-checked `vendor/kopis/src/pke.rs` (`compress_to_r10`, `compress_to_rt`, `decode_msg`) against Python and Lean formulas, confirmed zero `native_decide`, zero raised `maxHeartbeats`, fast kernel build (~1.6s cached / ~5s cold), and ran `python3 scripts/check_rust_vectors.py --require-ref` independently (PASS, 10 pks & 20 cts round-tripped).
   - **Wave 3 Release Files (`LICENSE-MIT`, `LICENSE-APACHE`, `README.md`, `docs/xiphos-security-analysis.md`):** Verified dual MIT / Apache-2.0 texts, verified `README.md` adheres strictly to the minimal zero-claims build/CI/license format (`#57`), and verified all 80 cited fully-qualified `Xiphos.*` declarations (and 220 total resolved Lean declarations) in `docs/xiphos-security-analysis.md` elaborate cleanly against `import Xiphos` via `lake env lean --stdin` with zero overclaiming.
2. **Model bridge seam:** `Xiphos/Kopis/Bridge.lean` ties `Kopis.PKE` + `Kopis.Serialize` to `Xiphos.Spec` and `Xiphos.Security.MLWR`; `Xiphos/Kopis/DFR.lean` ties `Kopis.Ring` + `Kopis.PKE` (`pkeDecrypt_eq_of_not_kopisNoiseQExceeds`, `kopis{768,1024}_pke_decrypt_fail_prob_le_of_noise_model`) to the ROM/QROM DFR expressions; `Xiphos/Fixtures/RustVectors.lean` exercises `kopis768XiphosPrimitives` on concrete non-zero inputs; `Xiphos/Security/UnifiedROM.lean` wires one `UnifiedCcaAdversary` across Games 0→4; and `Xiphos/QROM/InteractiveQROM.lean` wires one `InteractiveXiphosQAdv` / `InteractiveUnlinkQAdv` directly into `Xiphos.QROM.XiphosQROM` and `Xiphos.QROM.Capstones`.
3. **Instantiation seam:** Numeric bounds are instantiated at deployed Xiphos-768 and Xiphos-1024 literals (`M = 10^6`, `2^256`, `δ = 2⁻¹³⁶`/`2⁻¹⁶⁵` and Chernoff `2⁻¹³¹`/`2⁻¹⁵⁹`, `qH = 2^48`/`2^64`, `qD = 2^32`/`2^40`, `γ = 256, 320, 360` *(superseded in Wave 6 §9 — Committee Bug M5 proved `γ > 256` unsatisfiable for `256`-bit `H_FO` seeds; current `Xiphos/QROM/Capstones.lean` uses `γ = 224, 240, 256`)*) across `Capstones.lean`, `UnifiedROM.lean`, `Kopis/Spread.lean`, `Kopis/DFR.lean`, `QROM/Capstones.lean`, and `QROM/InteractiveQROM.lean` via exact `norm_num` / rational dyadic squaring (zero `native_decide`).
4. **Assumed vs. proven seam:** Every computational, statistical, rounding-error modeling, execution, and interactive Hop 1→2 bridge assumption is explicitly named in theorem hypotheses, module docstrings, and `docs/xiphos-security-analysis.md` (§2, §4.2). Zero hidden axioms or silent preconditions.
5. **Scope seam:** Classical ROM, concrete Kopis algebraic/wire/spread/Chernoff-DFR/differential-vector layers, deterministic Batch/U-12, and interactive 7-oracle Hilbert-space QROM (with explicit `InteractiveClosureFoBridge`) are sharply delimited; automated Rust extraction, hardware constant-time execution, correlated-error DFR convolution, and internal Hop 1→2 compressed-oracle lifting are explicitly out of scope.
6. **Trusted base seam:** Independently verified `Xiphos/TrustBoundary.lean` on `fe4b693`: **493** direct fully-qualified pins (**326 `assert_axioms`** + **167 `assert_computable`**; **0** `+native`; **0** deleted pins across Waves 1–3) and `Xiphos/CensusCheck.lean` (`assert_endpoint_census`). Across all **42** default-target modules (**38** non-test modules, **37,949 LOC**, **1,053** theorems/lemmas, **781** defs/structures; **35** core library modules excluding `Meta/` and `CensusCheck.lean`): **0 `sorry`**, **0 bespoke `axiom`**, **0 `native_decide`** in library proofs, **0 `@[csimp]`**, **0 `@[extern]`/`@[implemented_by]`/`unsafe`/`partial`/`opaque`**, **0 `set_option linter.* false`**, **0** structure field defaults, **0** missing docstrings, **0** mechanical `proof-comment-style` red flags. All **152/152** semantic endpoints are directly pinned.
7. **Vacuity & break-event fabrication seam:**
   - **Wave 1 mutation tests (6/6 failed elaboration as expected):** `DOMSEP_DIVERSIFY`, `pkeDecrypt` sign flip, skipping FO check (`Spec.lean`, `U12.lean`), `768000001` sample literal and `2^-88` tightening (`Capstones.lean`).
   - **Wave 2 mutation tests (10/10 failed elaboration as expected on `8de5b0d`):** `O2H.lean` (2), `CompressedOracle.lean` (2), `FailingGracefully.lean` (2), `XiphosQROM.lean` (1), `UnifiedROM.lean` (1), `Kopis/Serialize.lean` (1), `Kopis/Bridge.lean` (1).
   - **Wave 3 mutation tests on exact commit `fe4b693` (8/8 failed elaboration as expected, executed in `/tmp/xiphos-wave3-mutation` and cleaned up afterwards; cumulative 24/24 across Waves 1–3):**
     1. `MultiOracle.lean` (`mut01_multioracle_hybrid.lean`): off-by-one `k.val < r.val` → `k.val ≤ r.val` in `hybridClassicalOracle` — **FAILED as expected**.
     2. `MultiOracle.lean` (`mut02_multioracle_proj.lean`): dropping `.targetOracle` → `.fixedU LinearMap.id` in `compileBlockToFlatAux` — **FAILED as expected**.
     3. `InteractiveQROM.lean` (`mut03_interactive_drop_aead.lean`): dropping `aeadIndCpaAdvantage` from `xiphos_interactive_qrom_ind_cca2_u12_prob_le` — **FAILED as expected**.
     4. `InteractiveQROM.lean` (`mut04_interactive_drop_eik.lean`): dropping `2 * ε_ik` from `xiphos768_interactive_qrom_capstone` — **FAILED as expected**.
     5. `Kopis/DFR.lean` (`mut05_dfr_mgf_corrupt.lean`): corrupting Kopis-768 MGF bound `105987 / 100000` → `105980 / 100000` — **FAILED as expected**.
     6. `Kopis/DFR.lean` (`mut06_dfr_union_drop.lean`): dropping the `256` union-bound factor (`2 ^ 131` → `2 ^ 139`) in `kopis768_cbd_dfr_error_bound` — **FAILED as expected**.
     7. `Kopis/DFR.lean` (`mut07_dfr_1024_tighten.lean`): tightening Kopis-1024 rational Chernoff bound `2 ^ 167` → `2 ^ 170` — **FAILED as expected**.
     8. `Fixtures/RustVectors.lean` (`mut08_rustvec_bitflip.lean`): flipping 1 bit (`39` → `38`) in pinned `keygen-0.pk[0..5]` — **FAILED as expected**.
   - **Non-vacuity / satisfiability witnesses checked:** `InteractiveQAlg.trivial`, `QState.norm_basis`, `QAlg.trivial`, `mFfpNgAdvantage_eq_zero_of_correct` & `mFfpNgAdvantage_eq_one_of_always_failing`, `pkeDecrypt_pkeEncrypt_zero_secrets`, `kopis768_xiphosDecap_xiphosEncap_zero_secrets`, `xiphos768_nonzero_pke_roundtrip` & `xiphos768_nonzero_bridge_nonvacuity` (concrete non-zero `n = 256, ℓ = 3` witness), and `fixturePrimitives`/`fixtureNoteLayer`.
   - **Break-event non-fabricability checks (Waves 1–3 — PASSED):** `Game01Break`, `Game23Break`, `Game23KdfBreak`, `TableDisagreement`, `Collision`, `Game12Break`, `MFfpNgWitness`, and `QromClosureFoBreak` (used directly by `interactive_u12_multi_round_break_prob_le`).

---

## 3. Coverage Map (Per Spec Claim)

| Claim / Requirement | Lean Proof | Rust Prototype Test | Coverage | Notes |
|---|---|---|---|---|
| Xiphos-768 / 1024 parameter sets & wire sizes (`32/992/1088`, `32/1312/1472`) | `Params.lean`, `Kopis/Serialize.lean`, `Fixtures/{Vectors,RustVectors}.lean`, `Capstones.lean` | `crates/xiphos/src/kem.rs` (`const _` asserts), `vectors.rs` | **Both** | Prototype covers Xiphos-768 only; Lean covers both 768 and 1024 |
| Domain separators (`0x01..0x06`, `0x51..0x54`) disjoint & RFC 9861 valid | `Params.lean` (`allDomSeps_valid`, `allDomSeps_nodup`) | `crates/xiphos/src/lib.rs` (`domain_separators_are_disjoint_and_valid`) | **Both** | Verified by kernel `decide` (no `native_decide`) |
| Finding F-01: Kopis/Xiphos `DOMSEP_KGEXPAND` collision & linkability | `Params.lean` (`f01_*`), `Unlinkability.lean` (`f01_leaked_matSeed_links_keys`) | `crates/xiphos/tests/f01_kopis_key_reuse.rs` | **Both** | Lean also proves distinct separator eliminates collision |
| Kopis PKE algebraic correctness (`CompressToR10`, `CompressToRt`, `DecodeMsg`) & differential match | `Kopis/{Ring,PKE}.lean`, `Fixtures/RustVectors.lean` | `vendor/kopis/src/pke.rs`, `scripts/check_rust_vectors.py` | **Both** | Exact `[-p/4, p/4)` & `[-q/4, q/4)` bounds + non-zero `(256, 3)` witness + differential checker |
| Kopis byte packing (`10/4/6/1`-bit, `Vec10`, `Pk`, `Ct`) & F-04 every-992/1312-byte PK valid | `Kopis/Serialize.lean`, `Fixtures/RustVectors.lean` | `vendor/kopis/src/ser.rs`, `vectors/xiphos768.json`, `scripts/check_rust_vectors.py` | **Both** | Bit-for-bit match + kernel-checked `vectors/xiphos768.json` slices + 10 pk / 20 ct round-trips |
| Concrete Kopis-to-Xiphos & Kopis-to-MLWR bridge (`kopis_maskMsg_bijective`) | `Kopis/Bridge.lean`, `Fixtures/RustVectors.lean` (`xiphos768_nonzero_bridge_nonvacuity`) | — (protocol-level bridge theorem) | **Proof** | Closes Wave 1 Gap §1.3.2 with both zero-secret and non-zero witnesses |
| Kopis `CBD_μ` min-entropy (`>1436`/`>1718` bits), LWR-to-`γ`-spread, & Chernoff CBD DFR (`≤ 2⁻¹³¹`/`≤ 2⁻¹⁵⁹`) | `Kopis/Spread.lean`, `Kopis/DFR.lean` | `vendor/kopis/src/sample.rs` (CBD unit tests) | **Both** | Chernoff DFR proved under explicit independent-uniform rounding-error model; exact convolution (`2⁻¹³⁶`/`2⁻¹⁶⁵`) remains external `hDFR` |
| Xiphos KEM functional correctness (`XiphosDecap ∘ XiphosEncap`) & fallback trace | `Spec.lean`, `Kopis/Bridge.lean`, `Fixtures/RustVectors.lean` | `crates/xiphos/tests/xiphos.rs`, `vectors.rs`, `crates/xiphos-ct` | **Both** | Abstract, concrete Kopis-wired, and non-zero serialized witnesses proved |
| F-02 / F-04 FO re-encryption rejection (6 `reject-after-closure-success` + `note-after-decrypt-0`) | `Spec.lean` (`xiphosDecap_rejects_*`), `Fixtures/Vectors.lean` | `crates/xiphos-vectors/tests/vectors.rs`, `hybrid_notes.rs` | **Both** | Universal contrast + concrete constructive fixture model |
| Batch decapsulation: 3 reuse boundaries, scalar equivalence, cross-trial isolation | `Batch.lean` (`batchDecap_eq_scalar_xiphosDecap`, `batch_cross_trial_isolation`) | — (not implemented in prototype) | **Proof** | Prototype does not implement batch scheduling |
| Berik U-12 deferred check equivalence & Stage-1 FO validity invariant | `U12.lean` (`deferredOrder_toResult_eq_draftedOrder`, `deferredOrder_stage2_iff_fo_valid`) | `crates/xiphos-zcash/tests/{deferred,diff_orders}.rs` (200k outputs) | **Both** | Exact functional & Stage-1 characterization |
| Theorem 1: U-12 Zero-`s` leakage with exposed classical `ivk_c` (ROM & Interactive QROM) | `Game12.lean`, `UnifiedROM.lean`, `QROM/{FailingGracefully,XiphosQROM,InteractiveQROM}.lean` | — (security theorem) | **Proof** | Secret-free simulators `compileCcaGame2` / `simDecapU12FromDB` take no `s` |
| Diversified PK unlinkability (`M`-key & 3-key draft, one-shot MLWR, ROM & Interactive QROM) | `Unlinkability.lean`, `Capstones.lean`, `QROM/{XiphosQROM,Capstones,InteractiveQROM}.lean` | — (security theorem) | **Proof** | Zero factor-of-`M` loss; zero unproved lift hypotheses in interactive QROM; conditional on `mat_seed` secrecy (F-01) |
| Unified single-adversary Classical-ROM IND-CCA2 + U-12 (Games 0→1→2→3→4) | `UnifiedROM.lean` (`xiphos_unified_rom_ind_cca2_u12_prob_le`, `xiphos{768,1024}_unified_rom_capstone`) | — (security theorem) | **Proof** | Single `UnifiedCcaAdversary` + AEAD INT-CTXT for `dq.ctX = ct*` |
| Interactive 7-oracle Hilbert-space QROM O2H, Compressed Oracle, `q_D`-round telescoping, & HHM22+DFMS22 Closure-FO | `QROM/{Hilbert,Oracle,O2H,WalshHadamard,CompressedOracle,FailingGracefully,XiphosQROM,Capstones,MultiOracle,InteractiveQROM}.lean` | — (security theorem) | **Proof** | Escapes HHK17 `2⁻⁵` cliff; Hops 0→1, 2→3, 3→4, AEAD, Unlinkability lifted directly; Hop 1→2 multi-round bridge explicit in `InteractiveClosureFoBridge` |
| Security Analysis specification document (`docs/xiphos-security-analysis.md`) | All 80 `Xiphos.*` / 220 resolved Lean decls typechecked against `fe4b693` | — (companion ZIP spec doc) | **Proof** | Ready to drop into `draft-str4d-xiphos.md` (`TBD.`) |
| Zcash hybrid Orchard/Ironwood `ivk^X`, receiver, `KDF^XOrchard`, UA, compact sizes | `Fixtures/Vectors.lean` (size/typecode constants only) | `crates/xiphos-zcash/tests/*`, `vectors/hybrid-orchard.json` | **Test** | Concrete BLAKE2b/Pallas/ChaCha20-Poly1305/Sinsemilla tested in Rust |
| Zcash hybrid Sapling integration (`0x01`, `KDF^XSapling`, `0xFFFA`/`0xFFFC`) | `Fixtures/Vectors.lean` (`0xFFFA`/`0xFFFC` constants only) | — (`PROTOCOL_ID_SAPLING` constant only) | **Neither** | Sapling integration unimplemented & unformalized |
| Constant-time note-decryption closure in drafted order (F:347–350) | — | `crates/xiphos-ct` (fails on `orchard`: 36 taint sites, F-06) | **Neither** | Prototype diverges; U-12 deferred order passes Valgrind CT |

---

## 4. `fv-preflight` Per-File Audit Table (Wave 1 + Wave 2 + Wave 3)

### 4.1 Independent CI Gate Results (Re-run on `fe4b693`)

| Gate | Command | Result |
|---|---|---|
| Default-target build | `lake build --wfail` (`Xiphos`, `MetaCheck`, `CensusCheck`) | **PASS** (3,092 jobs, 0 warnings, 0 errors) |
| Endpoint census | `bash scripts/check_endpoint_census.sh` | **PASS** (`152 endpoint declaration(s), all pinned.`) |
| `@[csimp]` census | `bash scripts/check_csimp_census.sh` | **PASS** (`0 csimp declaration(s), all covered.`) |
| No umbrella imports | `bash scripts/check_no_umbrella_imports.sh` | **PASS** (0 violations) |
| Build coverage | `bash scripts/check_build_coverage.sh` | **PASS** (`3 target(s)` agree with CI; `42 module(s), all covered`) |
| Rust differential vectors | `python3 scripts/check_rust_vectors.py --require-ref` | **PASS** (`vectors/xiphos768.json` SHA-256 verified, 10 pks & 20 cts round-tripped, `vendor/kopis` anchors matched) |

### 4.2 Per-File `fv-preflight` & `proof-comment-style` Verdicts

| Module / Artifact | Wave | `fv-preflight` Verdict | Trust / Computability / Break Check | `proof-comment-style` Verdict |
|---|---|---|---|---|
| `Xiphos/Oracle/Comp.lean` | W1 | **Compliant** | Standard axioms; `Collision`/`ProjCollision` non-fabricable | **Compliant** (all decls documented, concise map) |
| `Xiphos/Oracle/Random.lean` | W1 | **Compliant** | 6 `_prob_le` endpoints pinned; `noncomputable` proof-side only | **Compliant** (all decls documented, 0 red flags) |
| `Xiphos/Params.lean` | W1 | **Compliant** | 7 `assert_axioms` pins; `decide` only; 0 defaults; F-01 lemmas | **Compliant** (all decls + fields documented, ≤4 lines) |
| `Xiphos/Kopis/Ring.lean` | W1 | **Compliant** | 3 `assert_axioms` pins; exact Kopis rounding; 0 `noncomputable` | **Compliant** (all decls documented, 0 red flags) |
| `Xiphos/Kopis/PKE.lean` | W1 | **Compliant** | 7 `assert_axioms` + 3 `assert_computable +choice`; non-vacuity witness | **Compliant** (all decls documented, scope stated) |
| `Xiphos/Kopis/Serialize.lean` | W2 | **Compliant** | 20 `assert_axioms` + 18 pure `assert_computable`; matches `ser.rs`; 1/1 mutation pass | **Compliant** (all decls documented, 0 red flags) |
| `Xiphos/Kopis/Spread.lean` | W2 | **Compliant** | 16 `assert_axioms` + 3 pure + 3 `+choice` `assert_computable`; exact `CBD_μ` math | **Compliant** (all decls documented, scope explicit) |
| `Xiphos/Kopis/Bridge.lean` | W2 | **Compliant** | 14 `assert_axioms` + 3 pure + 8 `+choice` `assert_computable`; zero-secret witness; 1/1 mutation pass | **Compliant** (all decls documented, 0 red flags) |
| `Xiphos/Kopis/DFR.lean` | W3 | **Compliant** (title fixed `#53`) | 29 `assert_axioms` (21 endpoints) + 4 pure + 2 `+choice` `assert_computable`; exact rational MGF/dyadic squaring; 0 `native_decide`; 3/3 mutation pass | **Compliant** (fixed `#53`: exact ePrint `2026/2268` title; honest independent-uniform & Chernoff scope) |
| `Xiphos/Spec.lean` | W1 | **Compliant** | 7 pure `assert_computable` + 8 `assert_axioms`; 0 defaults | **Compliant** (all decls documented, en-dash style) |
| `Xiphos/Batch.lean` | W1 | **Compliant** | 4 pure `assert_computable` + 4 `assert_axioms`; 3 reuse boundaries | **Compliant** (all decls documented, concise milestones) |
| `Xiphos/U12.lean` | W1 | **Compliant** | 4 pure `assert_computable` + 5 `assert_axioms`; exact Stage-1 iff | **Compliant** (all decls documented, scope explicit) |
| `Xiphos/Security/Model.lean` | W1 | **Compliant** | Pure defs/types; exposes `ivkC`; surgical imports; 0 defaults | **Compliant** (all decls documented, clean map) |
| `Xiphos/Security/Game01.lean` | W1 | **Compliant** | 5 `assert_axioms` + `game01Reduction` (`+choice`); `Game01Break` non-fabricable | **Compliant** (all decls documented, 0 red flags) |
| `Xiphos/Security/Game12.lean` | W1 | **Compliant** | 9 `assert_axioms` + 4 `+choice` `assert_computable`; `Game12Break` non-fabricable | **Compliant** (all decls documented, 0 red flags) |
| `Xiphos/Security/MLWR.lean` | W1 | **Compliant** | 3 `assert_axioms` + 3 pure `assert_computable`; one-shot tight `M`-block MLWR | **Compliant** (all decls documented, route map) |
| `Xiphos/Security/Game234.lean` | W1 | **Compliant** (fixed `#14`) | 6 `assert_axioms` + 1 pure + 4 `+choice` `assert_computable`; non-fabricable breaks | **Compliant** (fixed `#14`, 0 red flags) |
| `Xiphos/Security/Unlinkability.lean` | W1 | **Compliant** | 6 `assert_axioms` + 4 pure `assert_computable`; F-01 counterexample | **Compliant** (all decls documented, F-01 up front) |
| `Xiphos/Security/QROMBounds.lean` | W1 | **Compliant** | 7 `assert_axioms` (`_error_bound`); `norm_num` only; ePrint citations | **Compliant** (all decls documented, 0 red flags) |
| `Xiphos/Security/UnifiedROM.lean` | W2 | **Compliant** | 16 `assert_axioms` + 5 pure + 16 `+choice` `assert_computable`; single adversary Games 0→4; 1/1 mutation pass | **Compliant** (all decls documented, honest INT-CTXT & ROM scope) |
| `Xiphos/QROM/Hilbert.lean` | W2 | **Compliant** | 2 `assert_axioms` + 1 `+choice` `assert_computable`; `QState.norm_basis` witness; tight `Q=2P-I` bound | **Compliant** (all decls documented, 0 red flags) |
| `Xiphos/QROM/Oracle.lean` | W2 | **Compliant** | 4 `assert_axioms` + 9 `+choice` `assert_computable`; `QAlg.trivial` witness; 0 defaults | **Compliant** (all decls documented, 0 red flags) |
| `Xiphos/QROM/O2H.lean` | W2 | **Compliant** (ePrint fixed `#38`) | 18 `assert_axioms` + 6 `+choice` `assert_computable`; AHU19 Thm 3 tight factor 2; 2/2 mutation pass | **Compliant** (ePrint `2013/606` & `2018/904` verified) |
| `Xiphos/QROM/WalshHadamard.lean` | W2 | **Compliant** | 8 `assert_axioms` + 2 pure + 1 `+choice` `assert_computable`; full orthogonality & Fourier shift | **Compliant** (all decls documented, 0 red flags) |
| `Xiphos/QROM/CompressedOracle.lean` | W2 | **Compliant** (ePrint fixed `#39`) | 17 `assert_axioms` + 3 pure + 1 `+choice` `assert_computable`; exact purification + rank-3 commutator; 2/2 mutation pass | **Compliant** (ePrint `2018/276`, `2020/1305`, `2021/280` verified) |
| `Xiphos/QROM/FailingGracefully.lean` | W2 | **Compliant** (fixed `#40`) | 9 `assert_axioms` + 6 `+choice` `assert_computable`; load-bearing `hctInj`/`hpkInj`; non-fabricable `MFfpNgWitness`/`QromClosureFoBreak`; 2/2 mutation pass | **Compliant** (fixed `#40`: honest hybrid-lift scope & ePrint `2022/365`, `2021/280`) |
| `Xiphos/QROM/XiphosQROM.lean` | W2 | **Compliant** (fixed `#40`) | 10 `assert_axioms`; single-adversary chained QROM Games 0→4 + unlinkability; 1/1 mutation pass | **Compliant** (fixed `#40`: explicit hybrid-lift & residual scope) |
| `Xiphos/QROM/Capstones.lean` | W2 | **Compliant** (fixed `#40`) | 13 `assert_axioms` (4 bridges + 9 capstones/finite-security); exact `norm_num`; 0 `native_decide` | **Compliant** (fixed `#40`: uniform honesty ledger) |
| `Xiphos/QROM/MultiOracle.lean` | W3 | **Compliant** | 19 `assert_axioms` (13 endpoints) + 7 pure + 17 `+choice` `assert_computable`; exact purification, single/two-oracle folding, `q_D`-round telescoping; 2/2 mutation pass | **Compliant** (all decls documented, 0 red flags, 0 defaults) |
| `Xiphos/QROM/InteractiveQROM.lean` | W3 | **Compliant** | 8 `assert_axioms` (8 endpoints) + 8 `+choice` `assert_computable`; ONE adversary inhabits Games 0→4 + Unlinkability; 2/2 mutation pass | **Compliant** (all decls documented, explicit `InteractiveClosureFoBridge` honesty ledger) |
| `Xiphos/Fixtures/Vectors.lean` | W1 | **Compliant** | 3 `assert_axioms` + 4 pure `assert_computable`; constructive `rfl` proofs | **Compliant** (all decls documented, scope explicit) |
| `Xiphos/Fixtures/RustVectors.lean` | W3 | **Compliant** | 26 `assert_axioms` + 5 pure `assert_computable`; 0 `native_decide`; ~5s cold build; non-zero `(256, 3)` witness; 1/1 mutation pass | **Compliant** (all decls documented, SHA-256 provenance, mathematical register) |
| `Xiphos/Capstones.lean` | W1 | **Compliant** (fixed `#19`) | 17 `assert_axioms` (9 bridges + 8 capstones/finite-security); dead imports removed | **Compliant** (fixed `#19`, explicit per-hop scope) |
| `Xiphos.lean` | W1–W3 | **Compliant** | Exports all 34 library modules + `TrustBoundary`; no declarations | **Compliant** (root module) |
| `Xiphos/TrustBoundary.lean` | W1–W3 | **Compliant** | **493** direct fully-qualified pins (**326 `assert_axioms`** + **167 `assert_computable`**); 0 `+native`; 0 `sorry`; 0 deleted pins; covers 152/152 endpoints | **Compliant** (concise header map) |
| `scripts/check_rust_vectors.py` | W3 | **Compliant** | Zero third-party deps; parses `RustVectors.lean`; cross-checks `vectors/xiphos768.json` (10 pks, 20 cts) & `vendor/kopis`; graceful `ref/`-absent fallback | **Compliant** (clear docstring & exit codes) |
| `docs/xiphos-security-analysis.md` | W2–W3 | **Compliant** | All 80 `Xiphos.*` / 220 resolved Lean decls elaborated via `lake env lean --stdin`; 10 verified ePrint URLs; zero overclaiming | **Compliant** (matches Lean bounds, DFR model, & `InteractiveClosureFoBridge` exactly) |
| `README.md`, `LICENSE-MIT`, `LICENSE-APACHE` | W3 | **Compliant** | Minimal zero-claims `README.md` (`#57`) with exact build/CI commands; standard dual `MIT OR Apache-2.0` texts | **Compliant** (neutral, zero overclaiming) |

**Mechanical `proof-comment-style` and hygiene sweep across all 35 core library modules under `Xiphos/` (excluding `Xiphos/Meta/` and `Xiphos/CensusCheck.lean`):**
- Total default-target modules: **42** (**38** non-test modules / **37,949 LOC** / **1,053** theorems & lemmas / **781** defs & structures).
- Forbidden keywords (`sorry`, bespoke `axiom`, `native_decide`, `@[csimp]`, `@[extern]`, `@[implemented_by]`, `unsafe`, `partial`, `opaque`, `set_option linter.*`, `maxHeartbeats`): **0**.
- Structure field defaults: **0**.
- Missing declaration docstrings (`theorem`/`lemma`/`def`/`abbrev`/`structure`/`inductive`): **0**.
- Mechanical style red-flag grep (`§[0-9]`, `Step [0-9]`, unspaced em-dashes, `Fiat-Shamir`): **0**.
- All planned audit fixes across Waves 1–3 (including Wave 3 fix `#52` → `#53` on `Xiphos/Kopis/DFR.lean:64`) re-read and verified landed.

---

## 5. Positive Labels & Unchecked Surface

- **Implementation faithfully implements the spec** on the standalone Xiphos-768 KEM (`crates/xiphos/src/kem.rs` and `lib.rs` — key expansion, diversified key derivation, encapsulation, unconditional fallback and FO re-encryption decapsulation, and Valgrind CT cleanliness on Xiphos KEM itself) and on the Zcash hybrid Orchard/Ironwood key derivation, receiver encoding, `KDF^XOrchard`, and encryption formulas (`crates/xiphos-zcash/src/{keys,receiver,kdf,note_encryption}.rs`, modulo the F-06 closure CT divergence noted in Section 1.2).
- **Formalization faithfully follows the spec** across all 42 default-target modules (`Xiphos/Params.lean`, `Kopis/{Ring,PKE,Serialize,Spread,Bridge,DFR}.lean`, `Spec.lean`, `Batch.lean`, `U12.lean`, `Security/{Model,Game01,Game12,MLWR,Game234,Unlinkability,QROMBounds,UnifiedROM}.lean`, `QROM/{Hilbert,Oracle,O2H,WalshHadamard,CompressedOracle,FailingGracefully,XiphosQROM,Capstones,MultiOracle,InteractiveQROM}.lean`, `Fixtures/{Vectors,RustVectors}.lean`, `Capstones.lean`, `TrustBoundary.lean`, `CensusCheck.lean`), with zero `sorry`, zero bespoke axioms, zero `native_decide` in library proofs, zero `@[csimp]`, non-fabricable break structures, 24/24 passing mutation tests (6 Wave 1 + 10 Wave 2 + 8 Wave 3 on `fe4b693`), all 6/6 CI gates passing, and honest prose matching the proof terms across Lean docstrings, `docs/xiphos-security-analysis.md`, and `README.md`.

**Claims not checked by this audit:**
- Concrete Rust test execution (`cargo test`, `make ct`, `make bench`) and vendored `kopis` AVX2/NEON assembly backends were inspected statically in source/measurements (and cross-checked via `scripts/check_rust_vectors.py` against `vectors/xiphos768.json` and `vendor/kopis/src/`) rather than re-executed under Cargo/Valgrind in this environment.
- External C2SP `kopis@v1.0.0` specification text was cross-checked via the vendored `ref/xiphos-zcash-prototype/vendor/kopis/` implementation and comments rather than fetched over the network.
- Independent cryptanalytic hardness of Multi-Sample Decision-MLWR at `768,000,000` / `1,024,000,000` samples, Multi-Key Non-Generic Find-Failing-Plaintext (`M-FFP-NG`), fixed-matrix Kopis ciphertext `γ`-spreadness, and lattice-correlated Kopis rounding-error DFR convolution (`2⁻¹³⁶` / `2⁻¹⁶⁵`) are external computational/statistical assumptions outside the Lean proof.

---

## 6. Wave 4A Elegance & Simplification Audit (`helium-elegance`, base `82374de`)

Independent verification across all 5 refactoring lanes (`elegance-core-fixtures`, `elegance-kopis`, `elegance-rom`, `elegance-qrom-core`, `elegance-qrom-xiphos`) with zero edits made by the auditor to any `.lean` file, `Xiphos.lean`, `Xiphos/TrustBoundary.lean`, or `README.md`.

### 6.1 CI & Differential Gates (Re-run on `helium-elegance`)

| Gate | Command | Result |
|---|---|---|
| Default-target build | `lake build --wfail` (`Xiphos`, `MetaCheck`, `CensusCheck`) | **PASS** (3,092 jobs, 0 warnings, 0 errors; **1.58s** warm / **9.59s** incremental after refactor) |
| Endpoint census | `./scripts/check_endpoint_census.sh` | **PASS** (`endpoint census: 152 endpoint declaration(s), all pinned.`) |
| `@[csimp]` census | `./scripts/check_csimp_census.sh` | **PASS** (`csimp census: 0 csimp declaration(s), all covered.`) |
| No umbrella imports | `./scripts/check_no_umbrella_imports.sh` | **PASS** (0 violations) |
| Build coverage | `./scripts/check_build_coverage.sh` | **PASS** (`3 target(s)` agree with CI; `42 module(s), all covered by the default targets.`) |
| Rust differential vectors | `python3 scripts/check_rust_vectors.py --require-ref` | **PASS** (`vectors/xiphos768.json` SHA-256 `a81e00db0d3b33c5ea32dbc3b1887545ec8dfc0a02e4e164609363363cae87b7`, 10 pks & 20 cts round-tripped, `vendor/kopis/src/{consts,pke,ser}.rs` matched) |

### 6.2 Before vs. After LOC & Declaration Metrics (Base `82374de` → `helium-elegance`)

All 31 modified files (`git diff --stat 82374de -- Xiphos/`: **+8,584 / −17,303**, net **−8,719 LOC**):

| File | Lane | Before (`82374de`) | After | Delta | Cut % | Thm/Lem | Def/Struct |
|---|---|---:|---:|---:|---:|---:|---:|
| `Xiphos/Params.lean` | core-fixtures | 480 | 277 | −203 | −42.3% | 35 → 35 | 37 → 37 |
| `Xiphos/Spec.lean` | core-fixtures | 606 | 377 | −229 | −37.8% | 19 → 19 | 26 → 26 |
| `Xiphos/Batch.lean` | core-fixtures | 372 | 243 | −129 | −34.7% | 9 → 9 | 15 → 15 |
| `Xiphos/U12.lean` | core-fixtures | 438 | 264 | −174 | −39.7% | 10 → 11 | 11 → 11 |
| `Xiphos/Fixtures/Vectors.lean` | core-fixtures | 533 | 315 | −218 | −40.9% | 12 → 12 | 53 → 14 |
| `Xiphos/Fixtures/RustVectors.lean` | core-fixtures | 1,284 | 775 | −509 | −39.6% | 36 → 34 | 64 → 64 |
| `Xiphos/Kopis/Ring.lean` | kopis | 1,015 | 771 | −244 | −24.0% | 55 → 56 | 53 → 53 |
| `Xiphos/Kopis/PKE.lean` | kopis | 421 | 301 | −120 | −28.5% | 13 → 13 | 12 → 12 |
| `Xiphos/Kopis/Serialize.lean` | kopis | 883 | 521 | −362 | −41.0% | 42 → 46 | 27 → 27 |
| `Xiphos/Kopis/Spread.lean` | kopis | 739 | 531 | −208 | −28.1% | 40 → 38 | 22 → 22 |
| `Xiphos/Kopis/DFR.lean` | kopis | 1,682 | 1,068 | −614 | −36.5% | 67 → 67 | 24 → 24 |
| `Xiphos/Kopis/Bridge.lean` | kopis | 582 | 397 | −185 | −31.8% | 17 → 14 | 15 → 15 |
| `Xiphos/Security/Model.lean` | rom | 547 | 906 | +359 | +65.6% | 4 → 26 | 52 → 52 |
| `Xiphos/Security/Game01.lean` | rom | 638 | 345 | −293 | −45.9% | 16 → 12 | 6 → 6 |
| `Xiphos/Security/Game12.lean` | rom | 2,638 | 2,191 | −447 | −16.9% | 40 → 35 | 24 → 26 |
| `Xiphos/Security/MLWR.lean` | rom | 928 | 918 | −10 | −1.1% | 29 → 34 | 25 → 25 |
| `Xiphos/Security/Game234.lean` | rom | 1,400 | 1,009 | −391 | −27.9% | 19 → 18 | 31 → 31 |
| `Xiphos/Security/Unlinkability.lean` | rom | 552 | 529 | −23 | −4.2% | 12 → 11 | 14 → 14 |
| `Xiphos/Security/UnifiedROM.lean` | rom | 6,323 | 5,921 | −402 | −6.4% | 85 → 86 | 48 → 49 |
| `Xiphos/Security/QROMBounds.lean` | rom | 335 | 208 | −127 | −37.9% | 14 → 17 | 0 → 0 |
| `Xiphos/Capstones.lean` | rom | 756 | 728 | −28 | −3.7% | 24 → 27 | 0 → 0 |
| `Xiphos/QROM/Hilbert.lean` | qrom-core | 357 | 275 | −82 | −23.0% | 26 → 26 | 6 → 6 |
| `Xiphos/QROM/Oracle.lean` | qrom-core | 496 | 415 | −81 | −16.3% | 35 → 38 | 13 → 14 |
| `Xiphos/QROM/O2H.lean` | qrom-core | 985 | 717 | −268 | −27.2% | 47 → 46 | 13 → 13 |
| `Xiphos/QROM/WalshHadamard.lean` | qrom-core | 472 | 332 | −140 | −29.7% | 35 → 34 | 9 → 9 |
| `Xiphos/QROM/CompressedOracle.lean` | qrom-core | 2,814 | 1,950 | −864 | −30.7% | 102 → 111 | 46 → 46 |
| `Xiphos/QROM/FailingGracefully.lean` | qrom-xiphos | 970 | 749 | −221 | −22.8% | 24 → 24 | 18 → 18 |
| `Xiphos/QROM/XiphosQROM.lean` | qrom-xiphos | 783 | 572 | −211 | −26.9% | 14 → 14 | 7 → 7 |
| `Xiphos/QROM/MultiOracle.lean` | qrom-xiphos | 3,125 | 2,031 | −1,094 | −35.0% | 109 → 105 | 77 → 77 |
| `Xiphos/QROM/InteractiveQROM.lean` | qrom-xiphos | 2,281 | 1,300 | −981 | −43.0% | 25 → 31 | 46 → 46 |
| `Xiphos/QROM/Capstones.lean` | qrom-xiphos | 616 | 396 | −220 | −35.7% | 19 → 20 | 1 → 1 |
| **31 modified files total** | — | **36,051** | **27,332** | **−8,719** | **−24.2%** | — | — |
| **Non-test `Xiphos/` (excl. `Meta/Tests`)** | — | **37,913** | **29,194** | **−8,719** | **−23.0%** | **1,053 → 1,088** | **848 → 813** |
| **All 41 `Xiphos/**/*.lean` files** | — | **38,491** | **29,772** | **−8,719** | **−22.7%** | **1,079 → 1,114** | **867 → 832** |

Unchanged files (10): `Xiphos/TrustBoundary.lean` (568L), `Xiphos/CensusCheck.lean` (5L), `Xiphos/Oracle/Comp.lean` (220L), `Xiphos/Oracle/Random.lean` (425L), `Xiphos/Meta/{AxiomCheck,EndpointCensus}.lean` (513L, 131L), `Xiphos/Meta/Tests/*.lean` (578L total).

**Why reduction landed at −23.0% (−8,719 LOC) vs. the 50%–65% stretch target:** All 5 lanes prioritized preserving 100% of `TrustBoundary.lean` pins (0 pruned), cross-lane public APIs, readable proof structure (zero code-golfing), and zero theorem-strength regressions. Reaching 50%–65% would require pruning superseded Wave 1 wrappers in `Capstones.lean` (with corresponding `TrustBoundary.lean` pin removals) and structurally rewriting the largest remaining indivisible ROM proofs listed below for Wave 4B awareness:

- `Xiphos/Security/UnifiedROM.lean` (5,921L): `skipChalFo_vs_game1_on_pubLog_le` (438L), `unified_hop123_le` (381L), `guardCtStar_game1_fixed_le` (285L), `unified_prHitRe_le` (253L), `game3_guarded_to_unguarded_fixed_le` (203L).
- `Xiphos/Security/Game12.lean` (2,191L): `game12_fixed_seed_ind` (435L), `decapU12Game1Comp_unmatched_prob_le` (158L), `game12_hop_prob_le` (150L), `compileCcaGame2_div_count_le` (124L).
- `Xiphos/QROM/MultiOracle.lean` (2,031L): `purifiedStateAt_eq_branchState` (77L), `twoOracleRouter` (61L), `runSeqAux_conjUnitary` (57L).
- `Xiphos/QROM/CompressedOracle.lean` (1,950L): `norm_comm_dbPropProj_compO_le` (103L), `online_extract_error_bound` (76L), `commutator_collision_bound` (58L).

### 6.3 `TrustBoundary.lean` Pin Accounting (`fv-preflight` §1.5)

- **Deleted / pruned pins:** **0** (`git diff 82374de -- Xiphos/TrustBoundary.lean Xiphos.lean` is completely empty).
- **Total direct pins:** **493** (`326 assert_axioms` + `167 assert_computable`, **0 `+native`**), covering **152/152** semantic endpoints.

| Category | Count at `82374de` | Pruned | Added | Count on `helium-elegance` |
|---|---:|---:|---:|---:|
| `assert_axioms` | 326 | 0 | 0 | 326 |
| `assert_computable` | 167 | 0 | 0 | 167 |
| `+native(...)` | 0 | 0 | 0 | 0 |
| **Total direct pins** | **493** | **0** | **0** | **493** |

### 6.4 Theorem-Strength Regression & Forbidden-Token Audit

- **Signature & statement parity vs. `82374de`:**
  - All 18 non-QROM modified files: **100% byte-identical** pinned signatures.
  - 80 QROM pins had source-text signature diffs strictly from `section`/`variable` factoring (plus one parameter reorder in `xiphos_interactive_qrom_ind_cca2_u12_prob_le`: `InteractiveClosureFoBridge E A Z_ffp` vs. `Z_ffp E A`). All core IND-CCA2, zero-`s`, unlinkability, O2H, compressed-oracle, and Closure-FO conclusions verified identical with zero spurious `section` hypotheses (`#check` confirmed on `xiphos768_interactive_qrom_capstone` and `qrom_ind_cca2_u12_prob_le`).
  - All 80 backticked `Xiphos.*` declaration references in `docs/xiphos-security-analysis.md` elaborate cleanly against `import Xiphos`. (The 7 remaining `Xiphos.*` tokens are module names such as `Xiphos.Batch`.)
- **Forbidden-token sweep across 33 core library files (code-only, comments stripped; excl. `Meta/`, `TrustBoundary.lean`, `CensusCheck.lean`):** **0 hits** for `sorry`, `admit`, `axiom`, `native_decide`, `@[csimp]`, `@[extern]`, `@[implemented_by]`, `unsafe`, `partial`, `opaque`, `set_option linter.*`, `maxHeartbeats`, and umbrella imports (`import Mathlib` / `import Mathlib.Tactic`). **0** structure field defaults.

### 6.5 `proof-comment-style` & Docstring Audit (`fv-preflight` §5)

- **Mechanical red-flag grep:** 0 hits for `§[0-9]`, `Step [0-9]`, stale process prose, unspaced em-dashes, and `Fiat-Shamir` (incl. 0 hits on all 7 docstring-polished files); 1 benign match for `Hop 1 → 2 bridge` (`Xiphos/QROM/InteractiveQROM.lean:611`).
- **Public docstrings: CLOSED (0 missing across all 33 core library files).** Following the initial audit finding (152 public + 80 private missing), `elegance-kopis` (+101 lines) and `elegance-qrom-xiphos` (+69 lines) restored concise 1-line `proof-comment-style` docstrings on every missing public declaration (including all 24 previously missing `TrustBoundary.lean`-pinned declarations), confirmed via re-sweep and 6/6 CI gates.
- **Remaining private helpers without immediately preceding docstrings (80 total, 0 public):**
  - `elegance-core-fixtures`: **0** missing.
  - `elegance-rom`: **17** private (`Capstones` 2, `Game12` 9, `QROMBounds` 2, `UnifiedROM` 4).
  - `elegance-qrom-core`: **29** private (`CompressedOracle` 25, `O2H` 1, `Oracle` 3).
  - `elegance-qrom-xiphos`: **11** private (`Capstones` 2, `InteractiveQROM` 4, `MultiOracle` 5).
  - `elegance-kopis`: **23** private (`DFR` 14, `Serialize` 9).

### 6.6 Wave 4A Read-Only Scratch Mutation Test Log (15/15 Caught; 39/39 Cumulative)

All 15 mutations were executed read-only via `lake env lean --stdin` (zero working-tree edits or reverts needed):

| ID | Lane | File | Mutation | Result |
|---|---|---|---|---|
| M01 | core-fixtures | `Xiphos/Params.lean` | `DOMSEP_DIVERSIFY` `0x51` → `0x04` (collides with `DOMSEP_PKHASH`) | **CAUGHT** (`decide` failure) |
| M02 | core-fixtures | `Xiphos/Spec.lean` | Drop `ctEq P ct cprime` check in `XiphosDecapTrace` | **CAUGHT** (`change` tactic failed) |
| M03 | core-fixtures | `Xiphos/U12.lean` | Map `.botStage1` → `.botStage2` in `DeferredOrderStage2` | **CAUGHT** (unsolved goals) |
| M04 | core-fixtures | `Xiphos/Fixtures/RustVectors.lean` | Flip `keygen0PkPrefix8Coeffs` `39` → `38` | **CAUGHT** (`rfl` failure) |
| M05 | kopis | `Xiphos/Kopis/PKE.lean` | Sign flip `-` → `+` in `pkeDecrypt` | **CAUGHT** (type mismatch) |
| M06 | kopis | `Xiphos/Kopis/Serialize.lean` | Group stride `idx.val / 5` → `idx.val / 4` in `serializeElem10` | **CAUGHT** (`omega` failure) |
| M07 | kopis | `Xiphos/Kopis/DFR.lean` | Drop 256 union factor `(2^131)⁻¹` → `(2^139)⁻¹` | **CAUGHT** (proof failure) |
| M08 | kopis | `Xiphos/Kopis/DFR.lean` | Tighten Kopis-1024 MGF `10601/10000` → `10599/10000` | **CAUGHT** (unsolved goals) |
| M09 | rom | `Xiphos/Capstones.lean` | Tighten Xiphos-768 finite security `(2^86)⁻¹` → `(2^90)⁻¹` | **CAUGHT** (unsolved goals) |
| M10 | rom | `Xiphos/Security/Game01.lean` | Drop `q .H_div` from `game01_hop_prob_le` | **CAUGHT** (unsolved goals) |
| M11 | rom | `Xiphos/Security/UnifiedROM.lean` | Replace `aeadIntCtxtAdvantage ...` with `0` in `unified_hop123_le` | **CAUGHT** (unsolved goals) |
| M12 | qrom-core | `Xiphos/QROM/O2H.lean` | Drop factor `2` in `semiclassical_o2h_prob_le` | **CAUGHT** (`linarith` failure) |
| M13 | qrom-core | `Xiphos/QROM/CompressedOracle.lean` | Halve `8 * q^3` → `4 * q^3` in `qrom_collision_prob_le` | **CAUGHT** (unsolved goals) |
| M14 | qrom-xiphos | `Xiphos/QROM/MultiOracle.lean` | Off-by-one `k.val < r.val` → `k.val ≤ r.val` in `hybridClassicalOracle` | **CAUGHT** (unsolved goals) |
| M15 | qrom-xiphos | `Xiphos/QROM/InteractiveQROM.lean` | Zero out `2 * ε_ik` in `xiphos768_interactive_qrom_capstone` | **CAUGHT** (`linarith` failure) |

---

## 7. Wave 4B Independent Red-Team Audit (`helium-elegance`, vs. `2b2a0ff` & `82374de`)

Independent verification of `qrom-discharge-bridge` (`Xiphos/QROM/MultiCompressed.lean`), `rom-architecture` (`Xiphos/Security/UnifiedROM.lean`, `Xiphos/Capstones.lean`), `Xiphos.lean` / `Xiphos/TrustBoundary.lean` integration, and `docs-sync` (`docs/xiphos-security-analysis.md`). Zero edits made by the auditor to any `.lean` file, `Xiphos.lean`, `Xiphos/TrustBoundary.lean`, `README.md`, or `docs/xiphos-security-analysis.md`.

### 7.1 CI & Differential Gates (6/6 PASS)

| Gate | Command | Result |
|---|---|---|
| Default-target build | `/usr/bin/time -p lake build --wfail` (`Xiphos`, `MetaCheck`, `CensusCheck`) | **PASS** (3,093 jobs, 0 warnings, 0 errors; **`real 1.72s`**, `user 1.04s`, `sys 2.19s` warm) |
| Endpoint census | `./scripts/check_endpoint_census.sh` | **PASS** (`endpoint census: 166 endpoint declaration(s), all pinned.`) |
| `@[csimp]` census | `./scripts/check_csimp_census.sh` | **PASS** (`csimp census: 0 csimp declaration(s), all covered.`) |
| No umbrella imports | `./scripts/check_no_umbrella_imports.sh` | **PASS** (0 violations) |
| Build coverage | `./scripts/check_build_coverage.sh` | **PASS** (`3 target(s)` agree with CI; `43 module(s), all covered by the default targets.`) |
| Rust differential vectors | `python3 scripts/check_rust_vectors.py --require-ref` | **PASS** (`vectors/xiphos768.json` SHA-256 `a81e00db0d3b33c5ea32dbc3b1887545ec8dfc0a02e4e164609363363cae87b7`, 10 pks & 20 cts round-tripped, `vendor/kopis/src/{consts,pke,ser}.rs` matched) |

### 7.2 Exact Before/After LOC Comparison (`82374de` → `2b2a0ff` → Wave 4B)

Only 4 non-test `.lean` files changed vs. `2b2a0ff` (plus `Xiphos.lean` `+1` import and `docs/xiphos-security-analysis.md`; `README.md` verified **0 diff** vs. `2b2a0ff`):

| File | `82374de` | `2b2a0ff` | Wave 4B | vs. `2b2a0ff` | vs. `82374de` |
|---|---:|---:|---:|---:|---:|
| `Xiphos/QROM/MultiCompressed.lean` | 0 | 0 | 2,622 | **+2,622** | **+2,622** |
| `Xiphos/Security/UnifiedROM.lean` | 6,323 | 5,921 | 4,754 | **−1,167 (−19.7%)** | **−1,569 (−24.8%)** |
| `Xiphos/Capstones.lean` | 756 | 728 | 469 | **−259 (−35.6%)** | **−287 (−38.0%)** |
| `Xiphos/TrustBoundary.lean` | 568 | 568 | 587 | +19 | +19 |
| All other 34 non-test `Xiphos/` files | 30,266 | 21,977 | 21,977 | 0 | −8,289 |
| **TOTAL non-test `Xiphos/` (excl. `Meta/Tests`)** | **37,913** | **29,194** | **30,409** | **+1,215 (+4.2%)** | **−7,504 (−19.8%)** |
| **TOTAL incl. `Xiphos/Meta/Tests/` (578L)** | **38,491** | **29,772** | **30,987** | **+1,215** | **−7,504** |

- Non-test declarations: **1,083** theorems/lemmas, **789** defs/abbrevs/structures/inductives across 38 non-test modules under `Xiphos/`.
- `Xiphos.lean` diff vs. `2b2a0ff`: single added line `public import Xiphos.QROM.MultiCompressed`.

### 7.3 Exact `Xiphos/TrustBoundary.lean` Pin Diff vs. `2b2a0ff` (`fv-preflight` §1.5)

Total direct pins: **493 → 509** (**342 `assert_axioms`** + **167 `assert_computable`**, **0 `+native`**, **166/166** semantic endpoints pinned).

**Removed / pruned pins (2):**

| Removed Pin | `fv-preflight` §1.5 Justification |
|---|---|
| `assert_axioms Xiphos.Capstones.xiphos768_rom_ind_cca2_u12_capstone` | Superseded Wave 1 multi-adversary duplicate wrapper (`A01`/`A12`/`A2` un-wired across hops); replaced by strictly stronger single-adversary `Xiphos.Security.xiphos768_unified_rom_capstone` (same `768,000,000` MLWR samples, `2^256` spaces, `δ_768 = 2⁻¹³⁶`, plus explicit AEAD INT-CTXT for `dq.ctX = ct*`). |
| `assert_axioms Xiphos.Capstones.xiphos1024_rom_ind_cca2_u12_capstone` | Superseded Wave 1 multi-adversary duplicate wrapper; replaced by strictly stronger single-adversary `Xiphos.Security.xiphos1024_unified_rom_capstone` (same `1,024,000,000` MLWR samples, `2^256` spaces, `δ_1024 = 2⁻¹⁶⁵`, plus explicit AEAD INT-CTXT). |

**Added pins (18, all `assert_axioms` on `Xiphos.QROM.MultiCompressed`):**

1. `Xiphos.QROM.interactive_compressed3_equiv_uniform`
2. `Xiphos.QROM.xiphosComp3_equiv_uniform`
3. `Xiphos.QROM.interactive_compressed3_coll1_prob_le`
4. `Xiphos.QROM.interactive_compressed3_coll2_prob_le`
5. `Xiphos.QROM.interactive_compressed3_noColl_proj_prob_le`
6. `Xiphos.QROM.interactive_compressed3_slice3_extract_error_bound`
7. `Xiphos.QROM.unqueried_fo_enc_prob_le`
8. `Xiphos.QROM.xiphosComp3_noColl_proj_prob_le`
9. `Xiphos.QROM.xiphosComp3_fo_extract_error_bound`
10. `Xiphos.QROM.game0_hfo_replace_indep_semiclassical_prob_le`
11. `Xiphos.QROM.game0_hfo_replace_indep_hidden_msg_prob_le`
12. `Xiphos.QROM.game0_hfo_replace_indep_256_prob_le`
13. `Xiphos.QROM.xiphos_game0Avg3_to_game1Avg3_prob_le`
14. `Xiphos.QROM.xiphos_game1Avg3_to_noCollAvg3_prob_le`
15. `Xiphos.QROM.xiphos_full_interactive_qrom_u12_zero_s_leakage_prob_le`
16. `Xiphos.QROM.xiphos_full_interactive_qrom_ind_cca2_u12_prob_le`
17. `Xiphos.QROM.xiphos768_full_interactive_qrom_capstone`
18. `Xiphos.QROM.xiphos1024_full_interactive_qrom_capstone`

Headline axiom verification (`#print axioms`): `xiphos768_full_interactive_qrom_capstone`, `xiphos1024_full_interactive_qrom_capstone`, `xiphos_game1Avg3_to_noCollAvg3_prob_le`, `interactive_compressed3_equiv_uniform`, `xiphos768_unified_rom_capstone`, and `xiphos1024_unified_rom_capstone` depend **solely** on `[propext, Classical.choice, Quot.sound]`.

### 7.4 Deep Red-Team Audit: `MultiCompressed.lean`, `UnifiedROM.lean`, `Capstones.lean`, and Docs

1. **Refactored `UnifiedROM.lean` (`4,754L`) & `Capstones.lean` (`469L`) — zero theorem-strength regressions:**
   - `UnifiedROM.lean`: **0** public declarations removed, **0** added, **0** statement changes vs. `2b2a0ff` (and `82374de`); the sole regex header hit (`queryPubPkhFin_runRandom_bind_eq`) was confirmed byte-identical in type signature (pattern-matching theorem body).
   - `Capstones.lean`: **0** signature changes on surviving declarations; removed only the 3 public decls (`xiphos768_rom_ind_cca2_u12_capstone`, `xiphos1024_rom_ind_cca2_u12_capstone`, and 1-line alias `pmfDist_le_of_outerMeasure`) plus 2 private wrappers (`game24_concrete_256`, `rom_ind_cca2_u12_capstone_of`).
2. **`MultiCompressed.lean` (`2,622L`) — genuinely discharged vs. explicit residuals (no vacuity, no circularity):**
   - **Verified discharged internally (sound, non-vacuous):**
     - `CompDom3` / `XiphosCompDom3` disjoint-union domain reuses `CompressedOracle.lean` directly on a single `DB (XiphosCompDom3 T) m` state (zero duplicated Hilbert-space proofs).
     - `routeOracleTo3_compO_restores_clean` proves the ancilla `(a, b)` cleanly returns to `(Sum.inl x₁₀, 0#m)` after every routed `compO m` call; `interactive_compressed3_equiv_uniform` and `xiphosComp3_equiv_uniform` establish exact purification equivalence with uniform `(H_ct, H_pk, H_FO)`.
     - `commutator_sliceCollision_bound` handles populated slice cardinality `k`, `none` vs. `some v` cases, and exact commutation outside `Set.range emb`; `interactive_compressed3_coll{1,2}_prob_le`, `noColl_or_proj_disturb_le` (using `liftAdvOp_comm_dbPropProj`), and `xiphos_game1Avg3_to_noCollAvg3_prob_le` close **`hCollStep`** unconditionally on the single `CompDom3` state (`≤ 8 * q_ct^3 / 2^m + 8 * q_pk^3 / 2^m`).
     - `avg_foReprog_eq_avg_unif` proves `(r*, H) ↦ (H(m*, pkh*), foReprog H m* pkh* r*)` is an exact involution, so Game 2's uniform-`r*` reprogramming matches Game 1's unprogrammed uniform `H_FO` with **zero `hGame1AvgMatch` hypothesis**.
     - `buildGame23Avg3Data`, `buildGame34Avg3Data`, and `buildInteractiveAeadAdvAvg3` wire Hops 2→3, 3→4, and Game 4 AEAD with exact boundary equalities; `noncomputable` appears exclusively on proof-side Hilbert-space states, real-valued probabilities, and `Classical.choose` maximizing-witness reductions (`fv-preflight` §3 compliant).
   - **Honest red-team caveats & remaining residuals (transparently recorded):**
     - **`CompressedClosureFoResidual` (`hExtResidual`, `hFfpResidual`):** Still explicitly residual, and `probExt : Bool → ℝ` is structurally unconstrained (together the two fields assert `|probNoCollAvg3 - probGame2Avg3| ≤ ε_ik + gammaSpreadError + aeadForge + 2 * (qD + 1) * mFfpNgAdvantage`). In `probGame0Avg3`, `probGame1Avg3`, and `probGame2Avg3`, classical `O_dec` is held fixed on `E.baseTables` while quantum `(H_ct, H_pk, H_FO)` are uniform/compressed. The legacy `InteractiveClosureFoBridge` in `InteractiveQROM.lean` remains untouched with all three fields (`hCollStep`, `hExtStep`, `hFfpStep`).
     - **Game 0 `H_FO(m*, pkh*)` decoupling (standalone, not wired into `probGame0Avg3`):** `game0_hfo_replace_indep_semiclassical_prob_le` proves a sound triangle bound for arbitrary `pv`, `O_coupled`, and `O_indep` (the theorem does not enforce that `O_coupled` reads `foReprog` vs. `O_indep` reading `H_base`, and `pv` is fixed), while `game0_hfo_replace_indep_hidden_msg_prob_le` / `_256_` assume `pv` and `O_dec` do not depend on `m*`. Neither is wired into `probGame0Avg3` because `E.gameRealSampleDist` abstracts challenge-ciphertext sampling rather than deriving `instC` from `pkeEncrypt (H_FO(m*, pkh*))`.
     - **Conservative query-count parameter in `sum_fo_extract_disturbance_le_gammaSpreadError`:** `suffix3QueryCount` counts all `CompDom3` queries (`H_ct + H_pk + H_FO`) strictly after round `start`; accordingly `hq : ∀ r, qSuf r ≤ qFO` requires `qFO` to bound total 3-oracle suffix queries rather than `H_FO`-only suffix queries (sound as stated, though slightly looser than exploiting `dbSliceRelProj_compO_comm_of_outside`).
     - **Minor prose precision note in `docs/xiphos-security-analysis.md`:** Table A6 concisely writes that `MultiCompressed.lean` "discharges ... Game 0 `H_FO(m*, pkh*)` decoupling"; §4.2 item 6 accurately qualifies those as standalone theorems (`pv` fixed / independent of `m*`). Zero overclaiming on `CompressedClosureFoResidual` or `InteractiveClosureFoBridge`. `README.md` verified untouched.
3. **Forbidden tokens & docstrings (`fv-preflight` §2 & §5, `proof-comment-style`):**
   - **Forbidden tokens across 35 core library files (code-only, comments stripped):** **0 hits** (`sorry`, `admit`, `axiom`, `native_decide`, `@[csimp]`, `@[extern]`, `@[implemented_by]`, `unsafe`, `partial`, `opaque`, umbrella imports, `set_option linter.*`, `maxHeartbeats`). One benign prose mention of `` `sorry` `` occurs in `MultiCompressed.lean:2099` docstring.
   - **Public docstrings across 34 core library files (excl. `TrustBoundary.lean`):** **0 missing** (all 18 new `TrustBoundary.lean` pins documented).
   - **Private helpers without immediately preceding docstrings (Wave 4B touched files — flagged per `fv-preflight` §5, non-blocking for census):** `MultiCompressed.lean`: **6** (`foldUnitaries_cast_eq'`, `runSeqAux_liftAdvOp_eq_purifiedStateAux`, `sliceCollInv_liftRight2`, `routeOracleTo3_compO_restores_clean`, `sliceCollInv_routed_step`, `full_interactive_qrom_256_bound`); `UnifiedROM.lean`: **52** (increased from 4 in Wave 4A due to newly extracted private helpers); `Capstones.lean`: **1** (`u12_zero_s_leakage_capstone_of`, down from 2).
   - **Mechanical `proof-comment-style` red-flag grep (`MultiCompressed`, `UnifiedROM`, `Capstones`):** **0 hits** for `§[0-9]`, `Step [0-9]`, unspaced em-dashes, `Fiat-Shamir`, and stale process prose.

### 7.5 Wave 4B Read-Only Scratch Mutation Test Log (15/15 Caught; 54/54 Cumulative)

All 15 statement-level mutations were executed read-only via `lake env lean --stdin` (zero working-tree edits or reverts; initial `M04`/`M08`/`M09` attempts with missing `local instance`s were discarded and re-run cleanly with proper instances / direct assertions so every recorded catch reflects a genuine mathematical/type rejection):

| ID | Target | Mutation | Kernel Rejection |
|---|---|---|---|
| M01 | `MultiCompressed.lean` (`compDom3TableEquiv`) | Route slice 2 to `.inr ∘ .inr` instead of `.inr ∘ .inl` | **CAUGHT** (`Application type mismatch`) |
| M02 | `MultiCompressed.lean` (`interactive_compressed3_coll1_prob_le`) | Tighten `8 * q₁ ^ 3` → `4 * q₁ ^ 3` | **CAUGHT** (`Type mismatch`) |
| M03 | `MultiCompressed.lean` (`interactive_compressed3_coll2_prob_le`) | Tighten `8 * q₂ ^ 3` → `4 * q₂ ^ 3` | **CAUGHT** (`Type mismatch`) |
| M04 | `MultiCompressed.lean` (`xiphosComp3_noColl_proj_prob_le`) | Drop `qromCollBound (A.qRO .H_pk) m` term | **CAUGHT** (`Type mismatch`) |
| M05 | `MultiCompressed.lean` (`interactive_compressed3_slice3_extract_error_bound`) | Tighten `8 * qSuf` → `4 * qSuf` | **CAUGHT** (`Type mismatch`) |
| M06 | `MultiCompressed.lean` (`unqueried_fo_enc_prob_le`) | Tighten `(2 ^ γ)⁻¹` → `(2 ^ (γ + 1))⁻¹` | **CAUGHT** (`Application type mismatch`) |
| M07 | `MultiCompressed.lean` (`sum_fo_extract_disturbance_le_gammaSpreadError`) | Drop `hq : ∀ r, qSuf r ≤ qFO` hypothesis | **CAUGHT** (`omega could not prove the goal`) |
| M08 | `MultiCompressed.lean` (`game0_hfo_replace_indep_semiclassical_prob_le`) | Drop `∑ r, roundDisagreeProb ...` term | **CAUGHT** (`Type mismatch`) |
| M09 | `MultiCompressed.lean` (`xiphos_full_interactive_qrom_u12_zero_s_leakage_prob_le`) | Drop `qromCollBound` terms from `closureFoSimBound` | **CAUGHT** (`Type mismatch`) |
| M10 | `MultiCompressed.lean` (`xiphos_game1Avg3_to_noCollAvg3_prob_le`) | Drop `qromCollBound (A.qRO .H_ct) m` term | **CAUGHT** (`Type mismatch`) |
| M11 | `MultiCompressed.lean` (`xiphos768_qrom_bridge_eq`) | Corrupt Xiphos-768 sample literal `768000000` → `768000001` | **CAUGHT** (`omega could not prove the goal`) |
| M12 | `MultiCompressed.lean` (`foReprog`) | Assert `foReprog` reprograms an arbitrary non-target message `m2` | **CAUGHT** (`unsolved goals`) |
| M13 | `UnifiedROM.lean` (`xiphos768Params`) | Corrupt `mlwrScalarSamples` `768000000` → `768000001` | **CAUGHT** (`unsolved goals`) |
| M14 | `Capstones.lean` (`xiphos1024_samples_eq`) | Corrupt Xiphos-1024 sample literal `1024000000` → `1024000001` | **CAUGHT** (`omega could not prove the goal`) |
| M15 | `MultiCompressed.lean` (`game0_hfo_replace_indep_256_prob_le` bound) | Tighten `2 * q / 2^128` → `2 * q / 2^129` (`q > 0`) | **CAUGHT** (`linarith failed to find a contradiction`) |

---

## 8. Wave 5 Independent Red-Team Audit (`wave5-qrom-ct`, vs. `1f61f0c`)

Independent red-team verification of `Xiphos/Leakage/{ConstantTime,Stage1CT,SideChannelBridge}.lean` (`lean-ct-leakage`), `Xiphos/QROM/LiveCompressed.lean` (`qrom-live-compressed`), `benchmarks/apple_silicon_dudect/results.json` & `docs/apple-silicon-ct-report.md` (`apple-silicon-dudect`), `Xiphos.lean` / `Xiphos/TrustBoundary.lean` integration, and `docs/xiphos-security-analysis.md` (`docs-wave5`). Zero edits made by the auditor to any `.lean` file, `README.md`, `docs/xiphos-security-analysis.md`, `docs/apple-silicon-ct-report.md`, or `benchmarks/`.

**Wave 5 verdict:** **PASS — zero blocking defects, zero forbidden tokens, zero missing public docstrings, 6/6 CI & differential gates green (`lake build --wfail` in `1.59s`), `596` direct `TrustBoundary.lean` pins (`+87` vs. `1f61f0c`, `0` pruned, `181/181` endpoints pinned), all 24 checked headline theorems on standard Lean axioms only, 15/15 fresh read-only scratch mutation tests caught (69/69 cumulative Waves 1–5), and 100% numeric agreement between `results.json` and `docs/apple-silicon-ct-report.md`.** Non-blocking modeling/hygiene observations are recorded honestly in §8.4.

### 8.1 CI & Differential Gates (6/6 PASS)

| Gate | Command | Result |
|---|---|---|
| Default-target build | `/usr/bin/time -p lake build --wfail` (`Xiphos`, `MetaCheck`, `CensusCheck`) | **PASS** (3,097 jobs, 0 warnings, 0 errors; **`real 1.59s`**, `user 1.03s`, `sys 2.10s` warm) |
| Endpoint census | `./scripts/check_endpoint_census.sh` | **PASS** (`endpoint census: 181 endpoint declaration(s), all pinned.`) |
| `@[csimp]` census | `./scripts/check_csimp_census.sh` | **PASS** (`csimp census: 0 csimp declaration(s), all covered.`) |
| No umbrella imports | `./scripts/check_no_umbrella_imports.sh` | **PASS** (0 violations) |
| Build coverage | `./scripts/check_build_coverage.sh` | **PASS** (`3 target(s)` agree with CI; `47 module(s), all covered by the default targets.`) |
| Rust differential vectors | `python3 scripts/check_rust_vectors.py --require-ref` | **PASS** (`vectors/xiphos768.json` SHA-256 `a81e00db0d3b33c5ea32dbc3b1887545ec8dfc0a02e4e164609363363cae87b7`, 10 pks & 20 cts round-tripped, `vendor/kopis/src/{consts,pke,ser}.rs` matched) |

**Unchanged-surface verification vs. `1f61f0c`:** `git diff --stat 1f61f0c -- README.md Xiphos/Oracle Xiphos/Meta Xiphos/Security Xiphos/Kopis Xiphos/Fixtures` is **completely empty** (0 lines changed).

### 8.2 Exact LOC & `TrustBoundary.lean` Pin Diff (`1f61f0c` → `wave5-qrom-ct`)

| File | `1f61f0c` | `wave5-qrom-ct` | Delta |
|---|---:|---:|---:|
| `Xiphos/Leakage/ConstantTime.lean` | 0 | 523 | +523 |
| `Xiphos/Leakage/Stage1CT.lean` | 0 | 1,085 | +1,085 |
| `Xiphos/Leakage/SideChannelBridge.lean` | 0 | 666 | +666 |
| `Xiphos/QROM/LiveCompressed.lean` | 0 | 4,073 | +4,073 |
| `Xiphos/TrustBoundary.lean` | 587 | 683 | +96 |
| All other non-test `Xiphos/**/*.lean` files | 29,822 | 29,822 | 0 |
| **TOTAL non-test `Xiphos/` (excl. `Meta/Tests`)** | **30,409** | **36,852** | **+6,443** |
| **TOTAL incl. `Xiphos/Meta/Tests/` (578L, 4 files)** | **30,987** | **37,430** | **+6,443** |

- `Xiphos.lean` diff vs. `1f61f0c`: `+4` imports (`LiveCompressed`, `ConstantTime`, `Stage1CT`, `SideChannelBridge`).
- **`TrustBoundary.lean` pin accounting (`fv-preflight` §1.5):** **509 → 596** (**`+87` added, `0` pruned, `0` `+native`**, **181/181** semantic endpoints pinned):

| Category | `1f61f0c` | Pruned | Added (`LiveCompressed`) | Added (`Leakage`) | `wave5-qrom-ct` |
|---|---:|---:|---:|---:|---:|
| `assert_axioms` | 342 | 0 | +25 | +33 | **400** |
| `assert_computable` | 167 | 0 | 0 | +29 | **196** |
| `+native(...)` | 0 | 0 | 0 | 0 | **0** |
| **Total direct pins** | **509** | **0** | **+25** | **+62** | **596** |

- **Axiom verification (`#print axioms`, 24 headline Wave 5 theorems via `lake env lean --stdin`):**
  - No axioms: `Xiphos.Leakage.IsCT.bind`.
  - `[propext]`: `sym_decrypt_select_isCT`, `stage1_u12_isCT`.
  - `[propext, Quot.sound]`: `branching_aead_not_isCT`, `stage1U12CT_val_eq`.
  - `[propext, Classical.choice, Quot.sound]`: `kopis768_stage1_u12_isCT`, `kopis1024_stage1_u12_isCT`, `leakage_augmented_rom_ind_cca2_prob_le`, `leakage_augmented_qrom_ind_cca2_prob_le`, `branching_closure_recovers_pc_oracle`, `branching_closure_distinguishes_behind_botStage1`, `decompAllLift_slice3_dynamic_rel_prob_le`, `interactive_compressed3_slice3_extract_tight_error_bound`, `sum_fo_extract_disturbance_tight_le_gammaSpreadError`, `liveDB_equiv_uniform_interactiveProb`, `measProb_liveAncillaDB_eq_liveDB`, `xiphos_game0Live_to_game1Live_prob_le`, `probGame0Live_eq_avg_foReprog`, `xiphos_live_coll_proj_prob_le`, `xiphos_live_unextracted_valid_ct_prob_le`, `live_decap_vs_sim_trichotomy`, `compressed_mFfpNg_hit_prob_le`, `xiphos_live_qrom_u12_zero_s_leakage_prob_le`, `xiphos_live_qrom_ind_cca2_u12_prob_le`.
- **Forbidden-token sweep across 38 core library files (code-only, comments stripped; excl. `Meta/`, `CensusCheck.lean`, `TrustBoundary.lean`):** **0 hits** for `sorry`, `admit`, `axiom`, `native_decide`, `@[csimp]`, `@[extern]`, `@[implemented_by]`, `unsafe`, `partial`, `opaque`, `maxHeartbeats`, `set_option linter.*`, and umbrella imports.
- **Docstrings & `proof-comment-style` sweep across the 4 new Wave 5 files:**
  - **Missing public docstrings:** **0** (all 87 new `TrustBoundary.lean` pins documented).
  - **Missing private docstrings:** **0** in `ConstantTime.lean`, `Stage1CT.lean`, and `SideChannelBridge.lean`; **7** in `LiveCompressed.lean` (`decompSubset_kernel_symm`, `decompSubset_kernel_real`, `dbPartitionEquiv`, `decompSubsetLift_apply_merge`, `prod_stdDecompMat_mul_self`, `genSliceCollInv_liftRight2`, `genSliceCollInv_routeDyn`).
  - **Mechanical red flags (`§[0-9]`, `Step [0-9]`, stale prose, unspaced em-dashes, `Fiat-Shamir`):** **0 hits**.

### 8.3 Empirical Apple Silicon M5 Ultra Cross-Check (`results.json` vs. Report)

Independently parsed `benchmarks/apple_silicon_dudect/results.json` and cross-checked every metric against `docs/apple-silicon-ct-report.md` and `docs/xiphos-security-analysis.md` §5.2:

- **Hardware / timer / `DIT` probe:** Apple M5 Ultra (`aarch64` macOS), `cntfrq_el0 = 1,000,000,000 Hz`, `mach_timebase_info = 125 / 3` (`~41.667 ns`, 24 MHz underlying clock quantization caveat disclosed verbatim), cross-check `wall = 3.943 ms / cntvct = 3.943 ms / mach = 3.943 ms`; EL0 `MSR DIT, #1` **permitted** (`exit_code = 0`, `signal = None`, `0x0000000000000000 → 0x0000000001000000 → 0x0000000000000000`, opcodes `mrs x0, DIT` / `msr DIT, x8` confirmed).
- **Exact `dudect` numbers verified against `results.json`:**
  - `null_ctrl_aa_random_vs_random` (500k, `DIT=0`): `full_t = +1.599`, `max |t| = 2.068` (`−0.170 ns`) — PASS.
  - `pos_ctrl_broken_u12_perturbed_vs_flipped` (500k, `DIT=0`): `full_t = +109.227`, **`max |t| = 1,440.437` (`+294.787 ns`)** — FAIL (expected positive control, `10000136c: cbz w8`).
  - `proper_sym_select_valid_vs_invalid` (2M, `DIT=0` / `DIT=1`): `max |t| = 2.214` (`+0.053 ns`) / `3.038` (`+0.086 ns`) — PASS / PASS.
  - Primary U-12 PC oracle (`perturbed` vs `flipped`): initial 2M `DIT=0` `max |t| = 10.692` (`+0.600 ns`), `dit1` 2M `4.245` (`−0.207 ns`); diagnostic replicates all PASS (`DIT=0`: `2.546`, `2.226`, `2.101`, swapped `3.005`; `DIT=1`: `2.397`, `1.876`, `3.185`) vs. 2M A/A noise floor `9.696` (`DIT=0`) / `1.792` (`DIT=1`).
  - `honest` vs `random` (no-`memcpy` wrapper, 4/4 replicated): **`DIT=0` `max |t| = 148.015`, `168.983`, `165.419`, `165.538` (`−10.599` to `−12.641 ns`)** → **real hardware timing leak**; **`DIT=1` `5.246` (`−0.281 ns`), `2.724`, `2.323`, `2.161`** → collapses to noise when `MSR DIT, #1` is enabled (specific M5 Ultra unit not yet isolated).
  - `verify_honest_vs_rand_with_memcpy_dit1` (1M, `DIT=1`): `max |t| = 113.921` (`+12.662 ns`) — caller-side `Option::from` 564B `memcpy` (`b.ne` post-accept).
- **Mach-O release disassembly (`apple-silicon-dudect`, 752,792 bytes):** `any_udiv_sdiv_in_crypto_symbols = 0`; `hot_indirect_branches = 0` across all 4 targets; `_audit_sym_decrypt_select_564` (1,675 insns / 42 cond br / 19 `csel` / **0 secret branches**); `_audit_xiphos_decap_u12_proper_no_memcpy` (10,894 insns / 156 cond br / 29 `csel` / **0 secret branches**); `_audit_xiphos_decap_u12_proper` (10,905 insns / 158 cond br / 29 `csel` / **0 secret branches inside `decap`**); `_audit_xiphos_decap_u12_broken` (10,746 insns / 158 cond br / 17 `csel` / **1 secret branch** in `sym_decrypt_branching`).

### 8.4 Red-Team Semantic Audit & Non-Blocking Hygiene Notes

1. **`Xiphos/Leakage/{ConstantTime,Stage1CT,SideChannelBridge}.lean`:**
   - `IsCT f := ∀ pub sec₁ sec₂, (f pub sec₁).2 = (f pub sec₂).2` is non-vacuous and genuinely refuted by `branching_aead_not_isCT` on `symDecryptBranching`.
   - `stage1_u12_isCT`, `stage1U12CT_val_eq`, and `kopis{768,1024}_stage1_u12_isCT` faithfully cover the Stage-1 U-12 control flow, and `leakage_augmented_{rom,qrom}_ind_cca2_prob_le` achieve genuinely **0 extra advantage** by offline simulation (`stripUnifiedLeakAdv` / `stripLeakInteractiveQAdv`, exact `(qRO, qD)` preserved).
   - `branching_closure_recovers_pc_oracle` and `branching_closure_distinguishes_behind_botStage1` genuinely expose the 1-bit `aeadTagValid` oracle behind `.botStage1` before FO re-encryption.
   - *Non-blocking scope observations:* (a) `polyMapCT`, `polyMulCT`, `compressToR10CT`, and `fixedCostOpCT` run a fixed-bound dummy loop emitting public indices, discard its accumulator, and return the pure mathematical result (`polyMulCoeffCT` genuinely computes the convolution via `ctSelect`, proved in `polyMulCoeffCT_fst`); (b) `symDecryptSelect` calls `B.computeTag`/`B.chacha20Decrypt` directly inside `CTComp.bind` under public-length cost models (`poly1305Cost`, `chacha20Cost`); (c) `toGame01LeakComp`/`probGame0Avg3Leak` accept `actualLeak` as a callback parameter (shown satisfied by `stage1U12CT` via `stage1_u12_ct_satisfies_rom_leak_eq`); (d) `leakage_augmented_qrom_ind_cca2_prob_le` transfers across `CompressedClosureFoResidual` (`MultiCompressed.lean`), **not** `LiveClosureFoResidual` (`LiveCompressed.lean`) — accurately disclosed in `docs/xiphos-security-analysis.md` §5.1; (e) `_checkNote` in `stage1U12BranchingCT` is unused.
2. **`Xiphos/QROM/LiveCompressed.lean` (`4,073` LOC) & Honest QROM Residual Status:**
   - **Genuinely closed internally (zero vacuity, zero circularity):** `decompAllLift_slice3_dynamic_rel_prob_le` (exact factor `1`, `target` independent of slice 3), tight `suffixFOQueryCount` DFMS22 extraction (`norm_comm_dbSliceRelProj_threeStep_le`, `interactive_compressed3_slice3_extract_tight_error_bound`, `sum_fo_extract_disturbance_tight_le_gammaSpreadError`), live execution (`runInteractiveLiveDB`, `decompAllLift_runInteractiveLiveDB`, `validCompState_runInteractiveLiveDB`, `liveDB_equiv_uniform_interactiveProb`, `xiphosThreeStageLiveOracle_run_eq`), ancilla-compiled `compO m` execution (`runInteractiveLiveAncillaDB`, `measProb_liveAncillaDB_eq_liveDB`, `liveAncMeasProb_eq_avg`, `probGame1Live_eq_avgCompDom3`), live `hCollLive` (`xiphos_live_coll_proj_prob_le` with exact compute+uncompute budgets `A.qRO .H_ct + 2 * qD` and `A.qRO .H_pk + 2 * qD`), live Hop 0 → 1 (`xiphos_game0Live_to_game1Live_prob_le`), Game 0 `H_FO(m*, pkh*)` reprogramming/decoupling wiring (`probGame0Live_eq_avg_foReprog`, `game0Live_hfo_decouple_*`), single-round dynamic unqueried-`H_FO` bound (`xiphos_live_unextracted_valid_ct_prob_le`, exact factor `1`), 3-case trichotomy (`live_decap_vs_sim_trichotomy`), and compressed-DB `M-FFP-NG` hit bound (`compressed_mFfpNg_hit_prob_le`).
   - **Honestly isolated residual (`LiveClosureFoResidual`):** `hExtLive` (multi-round adaptive `unextractedValidCt` / `unpublishedDivForge` / `ε_ik` / `γ`-spread / `aeadForge` coupling) and `hFfpLive` (multi-round reduction from compressed-DB `.ffpWitness` events to non-interactive standard-basis `MFfpNgAdversary`), with `probExtLive : Bool → ℝ` structurally unconstrained.
   - *Non-blocking hygiene observations:* unused `have _ := hpub` in `xiphos_live_unextracted_valid_ct_prob_le`, trivial `w.fails = w.fails` conjunct in `live_decap_vs_sim_trichotomy`, and the 7 missing private docstrings listed in §8.2.
3. **`docs/apple-silicon-ct-report.md` arithmetic nit (non-blocking):** The §4 intro states `18 additional diagnostic experiments (32M extra traces)` while the actual sum in `results.json` is `diag_replicates` (10 × 2M = 20M) + `dit_verify` (1 × 2M + 7 × 1M = 9M) = **29M** extra traces; §4A writes `16M additional traces` for `perturbed` vs `flipped` while the 7 diagnostic `perturbed` vs `flipped` runs sum to **14M** extra traces (18M total including the initial 2M `DIT=0` and 2M `DIT=1` runs). All individual experiment statistics match `results.json` verbatim.

### 8.5 Wave 5 Read-Only Scratch Mutation Test Log (15/15 Caught; 69/69 Cumulative)

All 15 mutations were executed read-only via `lake env lean --stdin` (zero working-tree edits or reverts; initial draft attempts of `W5-M10`/`M12`/`M13` with missing `open Xiphos.Security` and `W5-M16` hitting `synthInstanceFailed` were discarded and excluded so every recorded catch below is a genuine kernel/type rejection):

| ID | Target | Mutation | Kernel Rejection |
|---|---|---|---|
| W5-M01 | `Stage1CT.lean` (`stage1U12CT`) | Insert 1-bit `branchIf innerOpt.isSome` into Stage 1 and assert `IsCT` | **CAUGHT** (`Tactic rfl failed` on distinct `.branch` trace) |
| W5-M02 | `Stage1CT.lean` (`symDecryptBranching`) | Assert `symDecryptBranching toyAeadCTBundle` satisfies `IsCT` with `symDecryptSelectTrace` | **CAUGHT** (`unsolved goals`) |
| W5-M03 | `Stage1CT.lean` (`branching_aead_not_isCT`) | Derive `False` by claiming `symDecryptBranching toyAeadCTBundle` is `IsCT` | **CAUGHT** (`unsolved goals`) |
| W5-M04 | `Stage1CT.lean` (`stage1U12CT_val_eq`) | Replace `DeferredOrderStage1` RHS with `.okStage1 ops.zeroPlaintext` | **CAUGHT** (`Tactic rfl failed`) |
| W5-M05 | `Stage1CT.lean` (`sym_decrypt_select_val_eq_branching`) | Claim `(symDecryptSelect toyAeadCTBundle k ()).1 = some ()` for all `k` | **CAUGHT** (`unsolved goals`) |
| W5-M06 | `ConstantTime.lean` (`ctSelect`) | Replace `ctSelect` with `branchIf cond` and assert `IsCT` | **CAUGHT** (`unsolved goals`) |
| W5-M07 | `SideChannelBridge.lean` (`unifiedGame0LeakDist_eq_strip`) | Drop `hct` hypothesis via `by intro; rfl` | **CAUGHT** (`Tactic rfl failed: Expected the goal to be a binary relation`) |
| W5-M08 | `SideChannelBridge.lean` (`branching_closure_distinguishes_behind_botStage1`) | Assert `cGood` and `cBad` yield identical `traceTookValidTagBranch` behind `.botStage1` | **CAUGHT** (`unsolved goals`) |
| W5-M09 | `SideChannelBridge.lean` (`stripLeakAdv_queryBound`) | Weaken query budget `qD + 1` → `qD` for `decQuery` | **CAUGHT** (`Application type mismatch`) |
| W5-M10 | `LiveCompressed.lean` (`xiphos_live_coll_proj_prob_le`) | Drop `+ 2 * qD` ancilla collision budget on `H_ct` and `H_pk` | **CAUGHT** (`Type mismatch`) |
| W5-M11 | `LiveCompressed.lean` (`xiphos_live_unextracted_valid_ct_prob_le`) | Tighten `(2 ^ γ)⁻¹` → `(2 ^ (γ + 1))⁻¹` | **CAUGHT** (`linarith failed to find a contradiction`) |
| W5-M12 | `LiveCompressed.lean` (`compressed_mFfpNg_hit_prob_le`) | Tighten leading factor `8` → `4` | **CAUGHT** (`Type mismatch`) |
| W5-M13 | `LiveCompressed.lean` (`xiphos_live_qrom_u12_zero_s_leakage_prob_le`) | Drop `+ 2 * qD` from `closureFoSimBound` collision budgets | **CAUGHT** (`Type mismatch`) |
| W5-M14 | `LiveCompressed.lean` (`interactive_compressed3_slice3_extract_tight_error_bound`) | Tighten `suffixFOQueryCount` factor `8` → `4` | **CAUGHT** (`Type mismatch`) |
| W5-M15 | `SideChannelBridge.lean` (`probGame0Avg3Leak_eq_strip`) | Drop `hct` hypothesis on interactive QROM transfer via `by intro; rfl` | **CAUGHT** (`Tactic rfl failed: Expected the goal to be a binary relation`) |

---

## 9. Wave 6 Independent Red-Team Audit (`wave6-zero-residual-qrom`, vs. `804fa49`)

Independent red-team audit of all seven new Wave 6 QROM modules (`HonestExperiment.lean`, `MixedCompressed.lean`, `LocalValidation.lean`, `CandidateExtraction.lean`, `FailureReduction.lean`, `UnpublishedAndIntegrity.lean`, `LiveCapstone.lean`), modified `Xiphos/QROM/Capstones.lean` (Committee Bug M5), rewired `Xiphos/Leakage/SideChannelBridge.lean`, `Xiphos.lean` / `Xiphos/TrustBoundary.lean` integration, and `docs/xiphos-security-analysis.md`. Zero edits made by the auditor to any `.lean` file, `Xiphos.lean`, `Xiphos/TrustBoundary.lean`, `README.md`, `docs/xiphos-security-analysis.md`, `docs/apple-silicon-ct-report.md`, or `benchmarks/`.

**Wave 6 verdict:** **PASS — zero blocking defects, zero `LiveClosureFoResidual` / `CompressedClosureFoResidual` / `InteractiveClosureFoBridge` references in `LiveCapstone.lean` or `SideChannelBridge.lean`, zero forbidden tokens across all 45 core library files, zero missing public docstrings across all 9 Wave 6 files, 6/6 CI & differential gates green (`lake build --wfail` in `1.61s`, `3,104` jobs), `681` direct `TrustBoundary.lean` pins (`596 → 681`, `+85` `assert_axioms`, `0` pruned, `216/216` endpoints pinned), all 35 checked headline theorems on standard Lean axioms only, 18/18 fresh read-only scratch mutation tests caught (87/87 cumulative Waves 1–6), and zero `/Users/` paths in Wave 6 docs.** Non-blocking docstring/witness-precision findings are recorded transparently in §9.4.

### 9.1 CI & Differential Gates (6/6 PASS)

| Gate | Command | Result |
|---|---|---|
| Default-target build | `/usr/bin/time -p lake build --wfail` (`Xiphos`, `MetaCheck`, `CensusCheck`) | **PASS** (3,104 jobs, 0 warnings, 0 errors; **`real 1.61s`**, `user 1.02s`, `sys 2.11s` warm) |
| Endpoint census | `./scripts/check_endpoint_census.sh` | **PASS** (`endpoint census: 216 endpoint declaration(s), all pinned.`) |
| `@[csimp]` census | `./scripts/check_csimp_census.sh` | **PASS** (`csimp census: 0 csimp declaration(s), all covered.`) |
| No umbrella imports | `./scripts/check_no_umbrella_imports.sh` | **PASS** (0 violations) |
| Build coverage | `./scripts/check_build_coverage.sh` | **PASS** (`3 target(s)` agree with CI; `54 module(s), all covered by the default targets.`) |
| Rust differential vectors | `python3 scripts/check_rust_vectors.py --require-ref` | **PASS** (`vectors/xiphos768.json` SHA-256 `a81e00db0d3b33c5ea32dbc3b1887545ec8dfc0a02e4e164609363363cae87b7`, 10 pks & 20 cts round-tripped, `vendor/kopis/src/{consts,pke,ser}.rs` matched) |

**Unchanged-surface verification vs. `804fa49`:** `git diff --stat 804fa49 -- README.md Xiphos/Oracle Xiphos/Meta Xiphos/Security Xiphos/Kopis Xiphos/Fixtures docs/apple-silicon-ct-report.md benchmarks/` is **completely empty** (0 lines changed).

### 9.2 Exact LOC & `TrustBoundary.lean` Pin Diff (`804fa49` → `wave6-zero-residual-qrom`)

| File | `804fa49` | `wave6-zero-residual-qrom` | Delta |
|---|---:|---:|---:|
| `Xiphos/QROM/HonestExperiment.lean` | 0 | 1,028 | +1,028 |
| `Xiphos/QROM/MixedCompressed.lean` | 0 | 1,991 | +1,991 |
| `Xiphos/QROM/LocalValidation.lean` | 0 | 908 | +908 |
| `Xiphos/QROM/CandidateExtraction.lean` | 0 | 1,446 | +1,446 |
| `Xiphos/QROM/FailureReduction.lean` | 0 | 1,334 | +1,334 |
| `Xiphos/QROM/UnpublishedAndIntegrity.lean` | 0 | 1,758 | +1,758 |
| `Xiphos/QROM/LiveCapstone.lean` | 0 | 2,068 | +2,068 |
| `Xiphos/QROM/Capstones.lean` | — | 457 | +61 *(+98/−37)* |
| `Xiphos/Leakage/SideChannelBridge.lean` | 666 | 787 | +121 *(+169/−48)* |
| `Xiphos/TrustBoundary.lean` | 683 | 779 | +96 |
| **7 new Wave 6 modules total** | **0** | **10,533** | **+10,533** |
| **Non-test `Xiphos/` (49 files, excl. `Meta/Tests`)** | **36,852** | **47,663** | **+10,811** |
| **All `Xiphos/**/*.lean` (53 files, incl. `Meta/Tests` 578L)** | **37,430** | **48,241** | **+10,811** |
| **`Xiphos.lean`** | — | **48** | **+7 imports** |

- **`TrustBoundary.lean` pin accounting (`fv-preflight` §1.5):** **596 → 681** (**`+85` added, `0` pruned, `0` `+native`**, **216/216** semantic endpoints pinned):

| Category | `804fa49` | Pruned | Added (Wave 6 Stage A) | Added (Wave 6 Stage B + Bridge) | `wave6-zero-residual-qrom` |
|---|---:|---:|---:|---:|---:|
| `assert_axioms` | 400 | 0 | +51 | +34 | **485** |
| `assert_computable` | 196 | 0 | 0 | 0 | **196** |
| `+native(...)` | 0 | 0 | 0 | 0 | **0** |
| **Total direct pins** | **596** | **0** | **+51** | **+34** | **681** |

- **Axiom verification (`#print axioms`, 35 headline Wave 6 theorems via `lake env lean --stdin`):**
  - `[propext, Quot.sound]` (computable): `firstCandidate_sound`, `firstCandidate_isSome_iff`.
  - `[propext, Classical.choice, Quot.sound]` (all remaining 33): `HonestSample.pubKeys_hpub`, `honestRealDecapOracle_eq_honestDecapOracle`, `honest_game01_hop_prob_le`, `programmed_compO_preserves_empty`, `avg_honest_mixed_live_eq_probHonestGame1`, `norm_comm_decompAtDB_subsetProjAtDB_le`, `abs_measProb_real_vs_diag_db_of_spread_le`, `firstCandidate_twoValued_fiber`, `live_suffix_candidate_disturb_le`, `extract_bound_le_gammaSpreadError`, `linear_recorded_round_diff_le`, `dbRel_hit_interleaved_prob_le`, `recorded_hybrid_le_mFfpNg_tail`, `pubKeyHash_collision_derived_prob_le`, `unpub_div_total_prob_le`, `qromIntCtxtAdversary_win_prob_eq`, `challenge_guard_prob_le`, `Capstones.gamma_le_m_of_nonempty`, `Capstones.gamma_le_256_of_isGammaSpread`, `Capstones.xiphos768_hhm22_escapes_hhk17_cliff_capstone`, `Capstones.xiphos768_qrom_finite_security`, `Capstones.xiphos1024_qrom_finite_security`, `live_hop12_zero_residual_prob_le`, `live_hop23_ow_o2h_prob_le`, `live_hop34_mlwr_prob_le`, `live_game4_aead_indCpa_prob_eq`, `honest_live_qrom_ind_cca2_u12_prob_le`, `honest_live_qrom_zero_rounds_eq`, `honest_live_qrom_perfect_correctness_zero`, `honest_live_qrom_honest_enc_accepts_one`, `ffp_and_ow_secret_free_check`, `Leakage.probHonestGame0Leak_eq_strip`, `Leakage.leakage_augmented_qrom_ind_cca2_prob_le`.

### 9.3 Evaluation of All 12 Wave 6 Completion Criteria

| # | Criterion | Verdict | Independent Verification Summary |
|---|---|---|---|
| 1 | **M1** — live `D_FO` simulator vs. frozen `E.simDecapOracle` | **PASS** | `HonestExperiment.lean` defines live `honestDecapOracle` / `honestRealDecapOracle` (`honestRealDecapOracle_eq_honestDecapOracle`); `MixedCompressed.lean` executes against live compressed `H_FO` (`runHonestMixedLive`, `avg_honest_mixed_live_eq_probHonestGame1`). |
| 2 | **M2** — `hpub` definitionally linking `s` and `pubKeys` | **PASS** | `HonestSample.pubKeys_hpub` proved by `rfl`, pinned in `TrustBoundary.lean`, `#print axioms` clean, `W6-M01` caught. |
| 3 | **M3** — `probNoCollLive` removed; birthday `M(M-1)/(2 N_h)` only | **PASS** | `0` hits for `probNoCollLive` across all 7 new files + `SideChannelBridge.lean`; `UnpublishedAndIntegrity.lean` proves `pubKeySeed_collision_prob_le`, `pubKeyHash_collision_prob_le`, `pubKeyHash_collision_codec_prob_le`, `pubKeyHash_collision_derived_prob_le` (`W6-M09` caught). |
| 4 | **M4** — authentic `ct*` + single-point `H_KDF` programming | **PASS** | `HonestSample.programHKdf` uses single-point `programAt (smp.challengeKdfKey cfg) smp.kStarBits smp.hKdf`; `honest_game01_hop_prob_le` bounds Hop `0 → 1` (`W6-M02` caught). |
| 5 | **M5** — `γ ≤ 256` everywhere in `Capstones.lean` | **PASS** | `gamma_le_m_of_nonempty` & `gamma_le_256_of_isGammaSpread` added; bridges tightened to `hγ : γ ≤ 256`; `0` occurrences of `320`/`360` in `Capstones.lean` (code or comments); bounds tightened to `2^-26/2^-34/2^-42` at `(2^48, 2^32)` and `2^-2/2^-10/2^-18` at `(2^64, 2^40)` (`W6-M11`/`M12`/`M13` caught); `docs/xiphos-security-analysis.md` updated cleanly (0 stale `320`/`360` or `2^-41`/`2^-17`/`2^-49`/`2^-58`/`2^-73` spread claims). |
| 6 | Zero `LiveClosureFoResidual` / `CompressedClosureFoResidual` in headline theorems | **PASS** | `0` code hits for `LiveClosureFoResidual`, `CompressedClosureFoResidual`, and `InteractiveClosureFoBridge` in both `LiveCapstone.lean` and `SideChannelBridge.lean`. |
| 7 | Explicit accounting of remaining structural witness links | **PASS (with §9.4 docstring-precision notes)** | `LiveHop12Witness` (incl. `hUnpubEq`, `ffpDom`, boundary `h*Start`/`h*End`), `hOwStep`, `kdf23*`, and `hGame3Match` inspected in full and accurately disclosed in `docs/xiphos-security-analysis.md` (§4.2 & §5.1). |
| 8 | All 4 mandatory non-vacuity sanity theorems (genuine vs. trivial) | **PASS (see §9.4 breakdown)** | Sanity 1 & 2 fully genuine; Sanity 3 genuine on `liveSimOracleFull` + quantum Born-rule path (assumes `findDbCandidate?` hit in `huniq_enc`); Sanity 4 mixes genuine invariance equalities `(1),(2)` with `rfl` projections `(3),(4)` backed by secret-free constructor types. |
| 9 | `TrustBoundary.lean` pin accounting (`596 → 681`) | **PASS** | Verified `+85` `assert_axioms`, `0` pruned, `0` `+native`, `485 assert_axioms + 196 assert_computable = 681`, `216/216` endpoints pinned. |
| 10 | `0` forbidden tokens / `0` missing public docstrings / `README.md` untouched | **PASS** | `0` forbidden tokens across all 45 core library files (code only, comments stripped); `0` missing public docstrings across all 9 Wave 6 files; `README.md`, `Xiphos/Oracle/*`, `Xiphos/Meta/*` 100% untouched. |
| 11 | `>= 12` fresh mutation tests caught | **PASS** | **18/18** fresh read-only scratch mutation tests caught via `lake env lean --stdin` (**87/87** cumulative Waves 1–6). |
| 12 | `6/6` CI gates green & zero `/Users/` paths in Wave 6 docs | **PASS** | All 6/6 CI & differential gates green (`lake build --wfail` in `1.61s`); `0` `/Users/` hits in `docs/xiphos-security-analysis.md`, `docs/audit-report.md`, and `README.md`. |

### 9.4 Red-Team Precision Notes (Non-Blocking)

1. **`LiveHop12Witness` docstring precision (`Xiphos/QROM/LiveCapstone.lean`):**
   - Field `hUnpubEq` has type `|probNoColl - probNoUnpub| ≤ pDiv + pPkFiber + pRhoColl + pPkhColl + pSpread` — an **inequality** witness (with caller-supplied sub-bounds `hUnpubDiv`, `hUnpubPkFiber`, `hUnpubColl`, `hUnpubSpread` not derived automatically from `runHonestMixedLive`), although its docstring calls it an "Exact equality". (`docs/xiphos-security-analysis.md` accurately describes it as an inequality witness.)
   - The `LiveHop12Witness` structure docstring states "zero residual probability-gap inequality fields anywhere in this structure", which overstates slightly because `hUnpubEq` and `ffpDom` are inequality fields, and `honest_live_qrom_ind_cca2_u12_prob_le` additionally carries `hOwStep` (explicit two-oracle O2H inequality), `kdf23*` (explicit hidden-`ss*`-fiber decoupling interface), `hGame3Match` (identifying `probHonestGame3` with `probHonestGame3Mlwr`), and caller-supplied intermediate probabilities (`probNoColl`, `probNoUnpub`, `probSameGuard`, `probKdfGuard`, `probGuarded`, `probExtracted`) bridged by `h*Start`/`h*End` equalities. Crucially, unlike the superseded `LiveClosureFoResidual` / `CompressedClosureFoResidual` black-box structures, every stage is wired through proved Stage A/B1 theorems and explicitly constructed RHS adversaries (`ffpAdv`, `intCtxtAdv`, `liveOwCpaAdversary`, `liveGame34KeysDist`, `liveGame34CtDist`, `liveAeadIndCpaAdv`).
2. **Detailed verdict on the 4 mandatory non-vacuity sanity theorems (`Xiphos/QROM/LiveCapstone.lean`):**
   - `honest_live_qrom_zero_rounds_eq`: **Genuine** — proves `probHonestGame1 = probHonestGame2` identically at `qD = 0` with zero extra hypotheses (`W6-M14` caught).
   - `honest_live_qrom_perfect_correctness_zero`: **Genuine** — proves `mFfpNgGameCorrProb = 0 ∧ δStar = 0 ∧ ∀ i, p i = 0` from perfect PKE correctness, any `StoppingSimLink`, and nonnegativity (`W6-M15` caught).
   - `honest_live_qrom_honest_enc_accepts_one`: **Genuine on `liveSimOracleFull` + quantum Born-rule path (with disclosed precondition)** — proves `liveSimMeasProb = 1` for a 1-round adversary submitting a real ciphertext (`W6-M17` caught), though `huniq_enc` supplies `findDbCandidate? ... = some (j, msg, pt)` directly and `hmem`, `hdiv`, `huniq_enc.1` are unused (`have _ := ...`).
   - `ffp_and_ow_secret_free_check`: **Mixed structural witness** — conjuncts (1) `honestView_eq_of_public_eq` and (2) `qromIntCtxtAdversary` equality under swapped secrets are genuine; conjuncts (3) `.challengeIdx = cfg.challengeIdx` and (4) `.readCandidate = readCand` are `rfl` projections backed by the syntactic absence of `HonestSample` / `SecretVec` / `SecData` in `liveOwCpaAdversary` and `mkSecretFreeMFfpNgAdv`.
3. **Minor hygiene inventory (all non-blocking):**
   - `▸` casts in code (comments stripped): `0` in `HonestExperiment`, `LocalValidation`, `CandidateExtraction`, `FailureReduction`, `Capstones`, and `SideChannelBridge`; `12` in `MixedCompressed.lean`, `1` in `UnpublishedAndIntegrity.lean`, `1` in `LiveCapstone.lean`.
   - Missing private docstrings across the 9 Wave 6 files (**0 missing public**): `MixedCompressed` 1 (`prod_stdDecompMat_mul_self_except`), `LocalValidation` 1 (`prod_stdDecompMat_mul_self_aux`), `CandidateExtraction` 1 (`list_findSome`), `Capstones` 2 (`qrom_u12_zero_s_leakage_256_le`, `qrom_ind_cca2_u12_256_le`).
   - `Step [0-9]` proof-body comments: `LocalValidation.lean` (2), `LiveCapstone.lean` (5).

### 9.5 Wave 6 Read-Only Scratch Mutation Test Log (18/18 Caught; 87/87 Cumulative)

All 18 mutations were executed read-only via `lake env lean --stdin` (zero working-tree edits). Draft attempts with wrong namespace qualifiers or argument order were discarded and re-run cleanly so every recorded catch below is a genuine mathematical/type rejection:

| ID | Target | Mutation | Kernel Rejection |
|---|---|---|---|
| W6-M01 | `HonestExperiment.lean` (`pubKeys_hpub`) | Link `(smp.pubKeys cfg j).2` to `j.rev` instead of `j` | **CAUGHT** (`Type mismatch`) |
| W6-M02 | `HonestExperiment.lean` (`honest_game01_hop_prob_le`) | Tighten factor `2` → `1` | **CAUGHT** (`Type mismatch`) |
| W6-M03 | `MixedCompressed.lean` (`progCompO_eq_compO_on_outside`) | Drop vanishing-at-`xStar` hypothesis | **CAUGHT** (`Tactic rfl failed`) |
| W6-M04 | `LocalValidation.lean` (`abs_measProb_real_vs_diag_db_of_spread_le`) | Tighten spread factor `2 * √2` → `√2` | **CAUGHT** (`Type mismatch`) |
| W6-M05 | `CandidateExtraction.lean` (`extract_bound_le_gammaSpreadError`) | Halve `gammaSpreadError` RHS | **CAUGHT** (`Type mismatch`) |
| W6-M06 | `CandidateExtraction.lean` (`norm_comm_candRecordOp_compO_le`) | Tighten commutator factor `4` → `2` | **CAUGHT** (`Type mismatch`) |
| W6-M07 | `FailureReduction.lean` (`dbRel_hit_interleaved_prob_le`) | Tighten interleaved DB-hit factor `8` → `4` | **CAUGHT** (`Type mismatch`) |
| W6-M08 | `FailureReduction.lean` (`ffp_corr_le_ng_add_ind`) | Drop factor `2` on `mFfpNgBitGuessAdv` | **CAUGHT** (`Type mismatch`) |
| W6-M09 | `UnpublishedAndIntegrity.lean` (`pubKeyHash_collision_prob_le`) | Halve birthday bound `2 * |PkHash|` → `4 * |PkHash|` | **CAUGHT** (`Type mismatch`) |
| W6-M10 | `UnpublishedAndIntegrity.lean` (`challenge_guard_prob_le`) | Drop `2 * qKdf / √|SharedSecret|` term | **CAUGHT** (`Type mismatch`) |
| W6-M11 | `Capstones.lean` (M5 ceiling) | Attempt to prove `320 ≤ 256` | **CAUGHT** (`unsolved goals`) |
| W6-M12 | `Capstones.lean` (`xiphos768_qrom_finite_security`) | Tighten `(2^48, 2^32, γ=256)` from `2^-42` → `2^-43` | **CAUGHT** (`Type mismatch`) |
| W6-M13 | `Capstones.lean` (`xiphos768_qrom_finite_security`) | Tighten `(2^64, 2^40, γ=256)` from `2^-18` → `2^-19` | **CAUGHT** (`Type mismatch`) |
| W6-M14 | `LiveCapstone.lean` (`honest_live_qrom_zero_rounds_eq`) | Apply `qD = 0` sanity theorem at `qD = 1` | **CAUGHT** (`Application type mismatch`) |
| W6-M15 | `LiveCapstone.lean` (`honest_live_qrom_perfect_correctness_zero`) | Mutate `δStar = 0` → `δStar = 1` | **CAUGHT** (`Type mismatch`) |
| W6-M16 | `SideChannelBridge.lean` (`probHonestGame0Leak_eq_strip`) | Drop `hct` constant-time hypothesis via `by intro; rfl` | **CAUGHT** (`Tactic rfl failed`) |
| W6-M17 | `LiveCapstone.lean` (`honest_live_qrom_honest_enc_accepts_one`) | Mutate acceptance probability `1` → `0` | **CAUGHT** (`Type mismatch`) |
| W6-M18 | `UnpublishedAndIntegrity.lean` (`unpub_div_total_prob_le`) | Drop `qD * (2^γ)⁻¹` spread term from `unpubDivError` | **CAUGHT** (`Type mismatch`) |

---

## 10. Wave 7 Elegance & Simplification Audit (`wave7-elegance-simplification`, vs. `a252b53`)

Summary of the Wave 7 multi-stage simplification and dead-code removal pass on branch `wave7-elegance-simplification` (baseline commit `a252b53`). **Wave 7 verdict (`auditor-wave7`): PASS** — zero blocking defects, zero theorem-statement weakenings (`49/49` headline theorems preserved), `4/4` Wave 6 sanity checks intact, M1–M5 preserved, `0` forbidden tokens, `0` missing public docstrings, `0` real `/Users/` paths, `6/6` CI & differential gates green (`lake build --wfail` in `25.565s`, `3,102` jobs), and **15/15** fresh read-only scratch mutation tests caught (**102/102** cumulative Waves 1–7).

### 10.1 Stage Summary

- **Stage 1 — Dead QROM removal (−6,695 LOC, −2 modules, −43 `assert_axioms` pins):** Deleted the superseded Wave 5 compressed-oracle modules `Xiphos/QROM/LiveCompressed.lean` (`−4,073`) and `Xiphos/QROM/MultiCompressed.lean` (`−2,622`), removed their imports from `Xiphos.lean` (`−2`), and removed their 43 `TrustBoundary.lean` pins (25 from `LiveCompressed.lean`, 18 from `MultiCompressed.lean`).
- **Stage 2 — Five parallel simplification tracks:** Simplified proofs, factored shared helpers, and tightened docstrings across `Xiphos/Security/*` + `Xiphos/Capstones.lean`, `Xiphos/Kopis/*` + `Xiphos/{Params,Spec,Batch,U12}.lean`, `Xiphos/QROM/*` core/foundations, the Wave 6 honest live QROM stack, and `Xiphos/Leakage/*` with **0 files growing** and **0 theorem statements weakened**.
- **Stage 2.5 — Deep factoring & superseded-wrapper pruning:** Pruned superseded Wave 2–4 interactive IND-CCA2 builder/capstone wrappers from `Xiphos/QROM/InteractiveQROM.lean` (`1,300 → 584`, `−716`, `−55.1%`) while retaining all Wave 6 / `SideChannelBridge` foundations and `Xiphos.QROM.xiphos_interactive_qrom_unlinkability_prob_le`; deeply factored `Xiphos/Security/UnifiedROM.lean` (`4,754 → 4,035`, `−719`, `−15.1%`); and ran pass 2 across the seven Wave 6 modules (`10,533 → 7,213`, `−3,320`, `−31.5%`).
- **Stage 3A — `TrustBoundary.lean` prune & minimal build fixes:**
  - Removed the exact **8** superseded `InteractiveQROM.lean` pins (**7** `assert_axioms` + **1** `assert_computable`) and updated the section header comment to `Interactive 7-Oracle QROM Lifting & Unlinkability`.
  - Verified vs. `a252b53`: **`681 → 630` pins** (`assert_axioms`: `485 → 435`, `−50`; `assert_computable`: `196 → 195`, `−1`; **`+native`: `0 → 0`**; **0 added**, **51 removed** = 43 Stage 1 + 8 Stage 2.5). Zero surviving pins dropped or weakened.
  - Two minimal cross-file fixes required by `lake build --wfail`:
    - `Xiphos/Fixtures/RustVectors.lean` (4 lines changed in-place, proof tactics only, 0 net LOC delta): added `deserializePkGen` to 4 `simp` lists in `encap3_pk_992_matches_rust`, `deserializePk768_vecB_coeff`, and `keygen0_pk_splice_matches_rust` (following `Kopis/Serialize.lean` factoring `deserializePk768 := deserializePkGen`).
    - `Xiphos/QROM/FailingGracefully.lean` (2 lines, argument order only): updated `@runCompAlg` implicit argument order in `QromClosureFoHybrid.hCollStep` (following `CompressedOracle.lean` `section` variable order `[Fintype X] [Fintype Z] {m q : ℕ}` + `[DecidableEq X]`).

### 10.2 CI & Differential Gates (6/6 PASS)

| Gate | Command | Result |
|---|---|---|
| Default-target build | `time lake build --wfail` (`Xiphos`, `MetaCheck`, `CensusCheck`) | **PASS** (`3,102` jobs, 0 warnings, 0 errors; **`25.565s`** wall, `44.77s` user / `13.53s` sys) |
| Endpoint census | `./scripts/check_endpoint_census.sh` | **PASS** (`endpoint census: 180 endpoint declaration(s), all pinned.`) |
| `@[csimp]` census | `./scripts/check_csimp_census.sh` | **PASS** (`csimp census: 0 csimp declaration(s), all covered.`) |
| No umbrella imports | `./scripts/check_no_umbrella_imports.sh` | **PASS** (0 violations) |
| Build coverage | `./scripts/check_build_coverage.sh` | **PASS** (`3 target(s)` agree with CI; `52 module(s), all covered by the default targets.`) |
| Rust differential vectors | `python3 scripts/check_rust_vectors.py --require-ref` | **PASS** (`vectors/xiphos768.json` SHA-256 `a81e00db0d3b33c5ea32dbc3b1887545ec8dfc0a02e4e164609363363cae87b7`, 10 pks & 20 cts round-tripped, `vendor/kopis/src/{consts,pke,ser}.rs` matched) |

Code hygiene scan (excl. `Meta/Tests/` & `Meta/AxiomCheck.lean`): `0 sorry`, `0 admit`, `0 axiom`, `0 native_decide`.

### 10.3 Complete Per-File Before/After LOC Table (`a252b53` → `wave7-elegance-simplification`)

Line counts use `splitlines()` (matching board #29; 5 edited files lack a trailing EOF newline — `FailingGracefully`, `InteractiveQROM`, `CompressedOracle`, `MultiOracle`, `O2H` — accounting for the 5-line difference vs. `wc -l`: non-test `32,462` vs. `32,467`, total `33,086` vs. `33,091`). `git diff --shortstat a252b53 -- Xiphos.lean Xiphos/` reports `43 files changed, 8171 insertions(+), 23369 deletions(-)` (42 files with net line deltas below plus `Xiphos/Fixtures/RustVectors.lean` with 4 lines edited in-place and 0 net delta).

| File | Baseline (`a252b53`) | After | Delta | % |
|---|---:|---:|---:|---:|
| `Xiphos/QROM/LiveCompressed.lean` | 4,073 | 0 | −4,073 | −100.0% |
| `Xiphos/QROM/MultiCompressed.lean` | 2,622 | 0 | −2,622 | −100.0% |
| `Xiphos/QROM/LiveCapstone.lean` | 2,068 | 1,095 | −973 | −47.1% |
| `Xiphos/Security/UnifiedROM.lean` | 4,754 | 4,035 | −719 | −15.1% |
| `Xiphos/QROM/InteractiveQROM.lean` | 1,300 | 584 | −716 | −55.1% |
| `Xiphos/QROM/UnpublishedAndIntegrity.lean` | 1,758 | 1,165 | −593 | −33.7% |
| `Xiphos/Security/Game12.lean` | 2,191 | 1,650 | −541 | −24.7% |
| `Xiphos/QROM/MixedCompressed.lean` | 1,991 | 1,459 | −532 | −26.7% |
| `Xiphos/QROM/FailureReduction.lean` | 1,334 | 893 | −441 | −33.1% |
| `Xiphos/QROM/CandidateExtraction.lean` | 1,446 | 1,102 | −344 | −23.8% |
| `Xiphos/QROM/CompressedOracle.lean` | 1,950 | 1,612 | −338 | −17.3% |
| `Xiphos/Leakage/Stage1CT.lean` | 1,085 | 792 | −293 | −27.0% |
| `Xiphos/QROM/MultiOracle.lean` | 2,031 | 1,786 | −245 | −12.1% |
| `Xiphos/Kopis/DFR.lean` | 1,068 | 835 | −233 | −21.8% |
| `Xiphos/QROM/O2H.lean` | 717 | 493 | −224 | −31.2% |
| `Xiphos/QROM/LocalValidation.lean` | 908 | 687 | −221 | −24.3% |
| `Xiphos/QROM/HonestExperiment.lean` | 1,028 | 812 | −216 | −21.0% |
| `Xiphos/QROM/FailingGracefully.lean` | 749 | 547 | −202 | −27.0% |
| `Xiphos/Kopis/Ring.lean` | 771 | 572 | −199 | −25.8% |
| `Xiphos/Security/MLWR.lean` | 918 | 741 | −177 | −19.3% |
| `Xiphos/Security/Game234.lean` | 1,009 | 871 | −138 | −13.7% |
| `Xiphos/Security/Unlinkability.lean` | 529 | 397 | −132 | −25.0% |
| `Xiphos/Leakage/SideChannelBridge.lean` | 787 | 680 | −107 | −13.6% |
| `Xiphos/Leakage/ConstantTime.lean` | 523 | 419 | −104 | −19.9% |
| `Xiphos/Kopis/Spread.lean` | 531 | 428 | −103 | −19.4% |
| `Xiphos/Security/Model.lean` | 906 | 805 | −101 | −11.1% |
| `Xiphos/QROM/Oracle.lean` | 415 | 324 | −91 | −21.9% |
| `Xiphos/Capstones.lean` | 469 | 393 | −76 | −16.2% |
| `Xiphos/Kopis/Bridge.lean` | 397 | 335 | −62 | −15.6% |
| `Xiphos/Security/Game01.lean` | 345 | 287 | −58 | −16.8% |
| `Xiphos/Kopis/Serialize.lean` | 521 | 464 | −57 | −10.9% |
| `Xiphos/TrustBoundary.lean` | 779 | 722 | −57 | −7.3% |
| `Xiphos/Kopis/PKE.lean` | 301 | 252 | −49 | −16.3% |
| `Xiphos/Security/QROMBounds.lean` | 208 | 162 | −46 | −22.1% |
| `Xiphos/QROM/WalshHadamard.lean` | 332 | 294 | −38 | −11.4% |
| `Xiphos/QROM/Capstones.lean` | 457 | 422 | −35 | −7.7% |
| `Xiphos/U12.lean` | 264 | 244 | −20 | −7.6% |
| `Xiphos/QROM/Hilbert.lean` | 275 | 264 | −11 | −4.0% |
| `Xiphos/Spec.lean` | 377 | 373 | −4 | −1.1% |
| `Xiphos/Params.lean` | 277 | 274 | −3 | −1.1% |
| `Xiphos.lean` | 48 | 46 | −2 | −4.2% |
| `Xiphos/Batch.lean` | 243 | 241 | −2 | −0.8% |
| **42 line-changed files subtotal** | **44,755** | **29,557** | **−15,198** | **−34.0%** |
| 8 unchanged-LOC non-test files (`CensusCheck`, `Fixtures/{RustVectors,Vectors}`, `Meta/{AxiomCheck,EndpointCensus}`, `Oracle/{Comp,Random}`, `QROM/XiphosQROM`) | 2,956 | 2,956 | 0 | 0.0% |
| **Non-test `Xiphos/` (excl. `Meta/Tests/` & `Xiphos.lean`)** | **47,663** | **32,467** | **−15,196** | **−31.88%** |
| 4 unchanged `Xiphos/Meta/Tests/` files | 578 | 578 | 0 | 0.0% |
| **Total `.lean` (`Xiphos.lean` + `Xiphos/**/*.lean`)** | **48,289** | **33,091** | **−15,198** | **−31.47%** |

- **Modules (`Xiphos.lean` + `Xiphos/**/*.lean`):** **54 → 52** (`−2`; excluding `Xiphos/Meta/Tests/`: **50 → 48**).
- **Pins (`Xiphos/TrustBoundary.lean`):** **681 → 630** (`435` `assert_axioms`, `195` `assert_computable`, `0` `+native`) | **Endpoints:** **180/180**.
- **Unchanged surface note:** `README.md`, `Xiphos/Oracle/*`, `Xiphos/Meta/*`, `docs/apple-silicon-ct-report.md`, and `benchmarks/` were untouched.

### 10.4 Honest Assessment vs. Aspirational Target & Audit Status

Wave 7 stopped cleanly at **32,467 non-test LOC (`−15,196`, `−31.88%`)** rather than the aspirational 24–28k target. Further reduction would require either dropping live exported theorems/specifications, deleting docstrings, or collapsing readable Lean proofs into unreadable mega-lines; stopping at 32.5k preserves 100% of surviving theorem strength, readable proof structure, and docstring coverage.

### 10.5 Independent Red-Team Audit (`auditor-wave7`): PASS

- **Theorem-statement integrity vs. `a252b53`:** `49/49` headline theorems present with **0 weakenings** (`36/49` byte-for-byte normalized signature identical, including all `Kopis/*`, `Capstones`, `Stage1CT`, `InteractiveQROM` unlinkability, and `22/22` `QROM/Capstones.lean` theorems with `γ ≤ 256` & `xiphos768_hhm22_escapes_hhk17_cliff_capstone`; remaining `13` have pure `section`/`variable` factoring or factored abbrevs with identical conclusions).
- **Wave 6 sanity checks & M1–M5 invariants:** `4/4` sanity theorems preserved with identical conclusions (`honest_live_qrom_honest_enc_accepts_one`, `honest_live_qrom_perfect_correctness_zero`, `honest_live_qrom_zero_rounds_eq`, `ffp_and_ow_secret_free_check`). M1 (`honestDecapOracle`, `honestRealDecapOracle`), M2 (`pubKeys_hpub`), M3 (`0` hits for `probNoCollLive`), M4 (`programHKdf` via `programAt`), and M5 (`gamma_le_256_of_isGammaSpread` & `QROM/Capstones`) all intact.
- **Minimal cross-file fixes & untouched surface:** `RustVectors.lean` (4-line `simp` list update) and `FailingGracefully.lean` (2-line `@runCompAlg` implicit arg order) verified zero weakening. `git diff a252b53 -- README.md Xiphos/Oracle/ Xiphos/Meta/ docs/apple-silicon-ct-report.md benchmarks/` is completely empty.
- **Forbidden tokens & hygiene:** Across all library `.lean` files (excl. `Meta/Tests/` & `Meta/AxiomCheck.lean`): `0 sorry`, `0 admit`, `0` bespoke `axiom`, `0 native_decide`, `0 @[csimp]`, `0 @[extern]`, `0 @[implemented_by]`, `0 unsafe`, `0 partial`, `0 opaque`, `0` umbrella Mathlib imports, `0` missing public docstrings, `0` real `/Users/` paths across `docs/`, `README.md`, `Xiphos/`, and `scripts/`, and `0` code refs to `LiveCompressed`, `MultiCompressed`, or `InteractiveClosureFoBridge`.
- **Two non-blocking prose/hygiene nits:** (a) `Xiphos/Leakage/SideChannelBridge.lean:58,72` doc-comment prose mentions `` `MultiCompressed` `` (0 code refs); (b) 5 edited `.lean` files lack a trailing EOF newline (`CompressedOracle`, `FailingGracefully`, `InteractiveQROM`, `MultiOracle`, `O2H`).
- **Fast read-only gates:** `5/5` PASS (`check_endpoint_census.sh` `180/180`, `check_csimp_census.sh` `0`, `check_no_umbrella_imports.sh`, `check_build_coverage.sh` `52/52`, `check_rust_vectors.py --require-ref`).

#### Wave 7 Read-Only Scratch Mutation Test Log (`15/15` Caught; `102/102` Cumulative Waves 1–7)

All 15 mutations were executed read-only via `lake env lean --stdin` (`rc = 1` genuine semantic rejection, zero repo edits):

| ID | Module | Mutation | Exit | Rejection |
|---|---|---|---:|---|
| W7-M01 | `UnifiedROM` | Tighten `xiphos_unified_rom_ind_cca2_u12_prob_le` bound to `0` | 1 | `unsolved goals` |
| W7-M02 | `Game12` | Tighten `u12_zero_s_leakage_prob_le` bound to `0` | 1 | `unsolved goals` |
| W7-M03 | `LiveCapstone` | Tighten `live_hop12_zero_residual_prob_le` (`liveHop12Bound → 0`) | 1 | `unsolved goals` |
| W7-M04 | `UnpublishedAndIntegrity` | Tighten `unpub_reencrypt_spread_prob_le` exponent `γ → γ+1` | 1 | `unsolved goals` |
| W7-M05 | `FailureReduction` | Drop factor `2` in `ffp_corr_le_ng_add_ind` | 1 | `Type mismatch` |
| W7-M06 | `MixedCompressed` | Halve `qromCollBound` constant `8 → 4` at `q=2, m=4` | 1 | `unsolved goals` |
| W7-M07 | `CandidateExtraction` | Tighten `extract_bound_le_gammaSpreadError` to `≤ 0` at `(1,1,2)` | 1 | `linarith failed to find a contradiction` |
| W7-M08 | `HonestExperiment` | Violate M4 `programAt_self` (overwritten value = old value) | 1 | `unsolved goals` |
| W7-M09 | `LocalValidation` | Drop `decompRestDB` in `decompAllOnDB_eq_comp` | 1 | `Type mismatch` |
| W7-M10 | `InteractiveQROM` | Tighten `xiphos_interactive_qrom_unlinkability_prob_le` to `≤ 1/4` | 1 | `unsolved goals` |
| W7-M11 | `Stage1CT` | Assert `IsCT` for branching AEAD decryptor (`symDecryptBranching`) | 1 | `Type mismatch` |
| W7-M12 | `SideChannelBridge` | Drop `hct` CT hypothesis in `unifiedGame0LeakDist_eq_strip` | 1 | ``Tactic `rfl` failed`` |
| W7-M13 | `DFR` | Tighten Xiphos-768 Chernoff ROM bridge `2⁻⁸¹ → 2⁻⁸³` (`q=2⁴⁸`) | 1 | `unsolved goals (⊢ False)` |
| W7-M14 | `QROM/Capstones` | Tighten `gammaSpreadError(2⁴⁰,2⁶⁴,256)` `2⁻¹⁹ → 2⁻²⁰` | 1 | `unsolved goals (⊢ False)` |
| W7-M15 | `Serialize` | Claim `deserializePk768 (serializePk768 pk)` zeroes `matSeed` | 1 | `unsolved goals` |

---

## 11. Wave 8: Audit-Ready Definitions & P0 Closure (`wave8-audit-ready-closure`, base `34fb7c9`)

> **Wave 9 supersession notice:** Independent Committee R2 review of commit `9366914` found substantive gaps in several Wave 8 closure claims below — notably contradictions in `LiveHop12Witness` (CF-01), unsatisfiability of legacy `FixedKeySeededSpreadAssumptionA4` at `pk = ⟨0, 0⟩` (CF-08), `qD = 0` degeneracy in `c1`, unbridged `2⁻¹³⁶`/`2⁻¹⁶⁵` DFR plugs, matrix-only unlinkability views, `IsCT.pure`/empty-contract vacuity, and unpinned CI actions / self-check-only vector script (M-8). **See [wave9-status.md](wave9-status.md) and §12 below for the authoritative Wave 9 status.** Section 11 is retained as a historical record of Wave 8.

Historical summary of the Wave 8 pass on branch `wave8-audit-ready-closure` (base `34fb7c9`). Stage 1 proof tracks (`@kopis`, `@rom`, `@qrom-w6`, `@qrom-fg`, `@leak`), Stage 2 (`Xiphos/TrustedDefs.lean`, tiered `Xiphos/TrustBoundary.lean`, `Xiphos/Meta/InhabitanceTests.lean`, `.github/workflows/lean.yml`), and `auditor-wave8` reported zero `sorry`, zero bespoke `axiom`, zero `native_decide`, zero `@[csimp]`, zero umbrella Mathlib imports, zero real `/Users/` paths, 6/6 CI gates green (`lake build --wfail` in `10s`, `3,104` jobs), and 20/20 scratch mutation tests caught (122/122 cumulative Waves 1–8).

### 11.1 Resolution of All Converged Frontier-Audit Findings

| Finding | File(s) | Definition- & Proof-Level Fix |
|---|---|---|
| **CF-01** | `Xiphos/QROM/LiveCapstone.lean`, `Xiphos/QROM/UnpublishedAndIntegrity.lean`, `Xiphos/QROM/FailingGracefully.lean` | Eliminated fixed-view/table point-collapse in `LiveHop12Witness`; intermediate probabilities are averaged over `honestFullDist` / `honestCtxNo{K,Ss,Kdf}Dist` with `qromSampledIntCtxtAdversary` (`PMF.bind`) and `quantum_hidden_fiber_with_prob_family_le`; `firstCandidate` and `findDbCandidate?` share canonical keys-first `(j, msg)` ordering. |
| **CF-02** | `Xiphos/QROM/LiveCapstone.lean` | Reconciled `liveSimOracleFull` across Games `2 → 2.25 → 2.5 → 2.75 → 3` with internal `live_game2_to_game225_ctColl_le` (`honestCtCollProb`), `live_game25_to_game275_prob_le` (charging `2 * q_KDF / √(2^m) + qD * matchCap / 2^m` for simulator classical `H_KDF` routing), `live_game275_to_game3_prob_le`, and internal `probHonestGame3_eq_game3Gen` (`hGame3Match` removed). |
| **CF-03** | `Xiphos/QROM/XiphosQROM.lean`, `Xiphos/QROM/FailingGracefully.lean`, `Xiphos/QROM/Capstones.lean` | Deleted the orphaned Wave 2 free-real QROM game chain and Closure-FO hybrid wrappers (retaining shared `PMF` bridges in `XiphosQROM.lean`); rewired `Xiphos/QROM/Capstones.lean` directly to `LiveCapstone.honest_live_qrom_ind_cca2_u12_prob_le` (`liveQromStatOverhead`) and `InteractiveQROM.xiphos_interactive_qrom_unlinkability_prob_le`. |
| **CF-04** | `Xiphos/Security/{Model,MLWR,Game234,UnifiedROM}.lean`, `Xiphos/Capstones.lean`, `Xiphos/QROM/{HonestExperiment,LiveCapstone}.lean` | Option 2 XOF decoupling: added explicit `genMatDistAdvantage`, `samplerDistAdvantage`, `MLWRConfig.ofSeeded`, `MKeyPkeScheme.ofSeeded`, `Game234Config.seededPke` (no `invGenMat`), `encodePk : T.Seed → Sample → T.Pk`, `XiphosAlg.ofPrimitives`, `decapU12With_ofPrimitives_eq_deferredOrderDecap`, `HonestQromConfig.ofUnifiedConfig`, `HonestMlwrBridge`, `live_hop3_genSecret_prob_le`, and `live_hop34_mlwr_prob_le`. |
| **CF-05** | `Xiphos/Security/UnifiedROM.lean` | Replaced abstract/decoupled Game 0 with real single-`matSeed` `unifiedGame0Dist` (`toGame0Comp` from `[]`) and genuine lazy-ROM `0 → 1` decoupling (`unified_game01_hop_prob_le` via `nonMsDivCount` and exact `game01FullErr`, zero dummy `le_add_right`). |
| **CF-06** | `Xiphos/QROM/InteractiveQROM.lean` | Joint-`H_div` interactive unlinkability: sampled `rho0, rho1 : T.Div → T.Seed` uniformly inside the expectation, constructed `view` matrices via `genMat (rho_i (divVec_i j))`, programmed `H_div(ms_i, d) = toSeedEquiv.symm (rho_i d)`, handled `ms0 = ms1` explicitly (`(Fintype.card T.Seed : ℝ)⁻¹`), and decoupled `genMat` via `unlinkGenMatAdv`. |
| **CF-07** | `Xiphos/QROM/FailingGracefully.lean` | Built canonical HHM22 `CanonicalMFfpNgGame` over independently sampled key families (`pubDist.prod keyDist`), public-only projection, and the actual PKE decryption-failure predicate; retired legacy fixed-key absolute failure-finding helpers under `legacyFixedKeyFfp*`. |
| **CF-08** | `Xiphos/Kopis/Spread.lean`, `Xiphos/QROM/Capstones.lean` | Renamed `kopisRandMatCtDist` → `kopisRandMatCbdCtHelper` (explicitly marked as a random-matrix CBD helper only); added `uniformBitVec256`, `uniformBitVec256_eq_uniform`, `IsSeededPkeGammaSpread` (with `.mono`, `.to_isPkeGammaSpread`, `.gamma_le_256`, `isSeededPkeGammaSpread_iff_uniform`), and named Assumption A4 `FixedKeySeededSpreadAssumptionA4` (`γ ≤ 255`; birthday-safe `γ ∈ {224, 240, 254, 255}` evaluated in `QROM/Capstones.lean`). |
| **CF-09** | `Xiphos/Leakage/{ConstantTime,Stage1CT,SideChannelBridge}.lean` | Reframed `CTComp` explicitly as a **shallow trace model** (Rust/LLVM CT audited externally via 15-config LLVM IR taint audit & M5 Ultra `dudect`/`DIT`). Added `BufferId` / `LeakEvent.memAccess`; returned real `fixedLoop` accumulators in `polyMapCT`, `polyMulCT`, `compressToR10CT` (`*_fst` proofs, non-`rfl`); added instrumented `Stage1CTOps.ctEqCt` (backed by `ctEqBytes`); renamed `fixedCostOpCT*` → `trustedFixedCostOp*`; removed legacy `CompDom3`/`probGame0Avg3*` shims; and coupled `SideChannelBridge` directly to `(stage1U12CT (gameStage1CTOps ...) ...).2` via `Stage1LeafCTContracts` (zero uncoupled `actualLeak`/`hct` callbacks). |
| **CF-10** | `Xiphos/Security/Unlinkability.lean`, `Xiphos/Capstones.lean` | Added adaptive classical-ROM unlinkability (`AdaptiveUnlinkabilityAdversary`, `unlink_rom_decouple_prob_le` at `(2 * q_div + 1) / |Seed|`, `adaptive_unlinkability_prob_le`, `adaptive_unlinkability_matrix_mlwr_prob_le`) and concrete Kopis-768/1024 capstones `xiphos{768,1024}_unlinkability_capstone`. |
| **CF-11** | `Xiphos/TrustedDefs.lean`, `Xiphos/Meta/InhabitanceTests.lean`, `Xiphos/TrustBoundary.lean` | Single-file TCB audit entrypoint `Xiphos/TrustedDefs.lean` (`331` LOC, zero proofs) and 5 machine-checked inhabitance/counterexample regression proofs in `Xiphos/Meta/InhabitanceTests.lean` (`1,958` LOC), imported in `Xiphos.lean` and pinned in Tier 0 of `Xiphos/TrustBoundary.lean`. |
| **CF-12** | `Xiphos/Kopis/DFR.lean` | Added `dfrLinearForm`, `innerTermEquiv`, `pkeNoiseRpIndices`, `pkeNoiseSignSecret`, `pkeNoiseRtIndex`; proved exact deterministic identity `pkeNoiseQ_coeff_eq_dfrLinearForm`; isolated `KopisDfrIndependenceAssumption` (`hmarg`); added `kopis{,768,1024}_pke_decrypt_fail_prob_le_of_independence`. |
| **H-02** | `Xiphos/QROM/FailingGracefully.lean`, `Xiphos/QROM/Capstones.lean` | Proved swapped-expectation bounds (`mFfpNgStopProbAt_prod_eq`, `mFfpNgStopProbAt_prod_le`, `mFfpNgGameIndProb_prod_le`, `sum_ffp_le_ng_add_δInd`, `recorded_hybrid_le_mFfpNg_δInd`) yielding tight `(qD + 1) * δInd` with no `8 * qFO^2 * G(t)` cliff (`canonical_mFfpNg_kopis_no_cliff`: `< 2^-71` and `< 2^-100` at `qD = 2^64`). |
| **H-03 / H-04** | `Xiphos/Security/{Game12,UnifiedROM}.lean`, `Xiphos/Capstones.lean` | Switched to key-averaged HHK17 `pkeMaxKeyDfr` and aligned exact unified classical-ROM + DFR bound `2(1 + 8 qH) δ + unifiedRomTailNum / 2^256` (`≤ 2⁻⁸² / 2⁻⁶⁶` for Xiphos-768 and `≤ 2⁻¹¹¹ / 2⁻⁹⁵` for Xiphos-1024; `rom_dfr_hop_sum_eq`, `xiphos{768,1024}_finite_security`, `xiphos{768,1024}_unified_rom_capstone` pinning concrete Kopis types, `kopis{768,1024}ByteMKeyPkeScheme`, typed equalities with zero `HEq`, and explicit selective challenge scope). |
| **M-03** | `Xiphos/Batch.lean` | Added `CompletionId (KeyId CtId InvId) := TrialId KeyId CtId × InvId`; updated `TaggedClosureResult` (`completionId`), `batchPhase2Checked` (now takes `invId`), `batch_checked_rejects_mispaired_trial`, `batch_cross_trial_isolation`; added `batch_checked_rejects_wrong_invocation` and `batch_checked_matched_eq_batchPhase2`. |
| **M-04** | `Xiphos/Params.lean` | Removed impossible global `Function.Injective` theorem `f01_distinct_domsep_separates_matSeed` on `XofQuery → Bytes 32`; kept `f01_distinct_domsep_separates_queries` with ROM collision-probability (`2^(-256)`) remark. |
| **M-05** | `Xiphos/QROM/FailureReduction.lean`, `Xiphos/QROM/LiveCapstone.lean` | Added `init_norm_le` and `failPre_isProj` to `RecordedHybridChain` and proved `recorded_hybrid_le_mFfpNg_indBound` (`(qD + 1) * δInd`) wired into `liveHop12Bound`. |
| **M-06** | `Xiphos/TrustBoundary.lean` | Reorganized into Tier 0 (trusted definitions, bridges, inhabitance/regression witnesses), Tier 1 (headline security theorems), and Tier 2 (supporting lemmas); pruned deleted Wave 2/legacy pins and added new Wave 8 pins (**`695` total**: `497` `assert_axioms` [`T0=102, T1=58, T2=337`] + `198` `assert_computable` [`T0=57, T1=0, T2=141`], `0 +native`). |
| **M-8** | `.github/workflows/lean.yml` | *(Superseded in Wave 9 §12)* Updated GitHub Actions CI workflow to run `lake build --wfail Xiphos MetaCheck CensusCheck`, all four `./scripts/check_*.sh` gates, and `python3 scripts/check_rust_vectors.py` — **correction:** at `9366914`, `vectors/xiphos768.json` was not tracked and `ref/` was gitignored, so CI ran only an internal self-check against Python formulas and used floating `@v4`/`@v1` tags. Fixed in Wave 9 (pinned SHAs + tracked `vectors/xiphos768.json` with `--require-ref`). |

### 11.2 Machine-Checked Inhabitance & Regression Suite (`Xiphos/Meta/InhabitanceTests.lean`, historical Wave 8 record)

*(Superseded in Wave 9 §12: `c1` was re-scoped as a `qD = 0` structural smoke test, `romWeak_unified_rom_inst` as a structural wiring check with `RHS ≥ 1`, and `c2` documented with its exact `1/4` gap — see [wave9-status.md](wave9-status.md).)* Historical Wave 8 summary (`1,958` LOC, zero `sorry`/axioms/`native_decide`):

1. **Concrete Kopis-768 & Kopis-1024 configs:** `kopis{768,1024}UnifiedConfig`, `kopis{768,1024}HonestQromConfig`, and `kopis{768,1024}HonestMlwrBridge`, instantiating `xiphos_unified_rom_ind_cca2_u12_prob_le`, `xiphos{768,1024}_unified_rom_capstone` (following the `#47` replacement of uninstantiable `HEq` with `kopis{768,1024}ByteMKeyPkeScheme` and typed equalities), and `honest_live_qrom_ind_cca2_u12_prob_le`.
2. **Defeats C-1 counterexample:** Concrete `M = 1, q_D = 0, Seed = BitVec 1` adversary accepting iff `pkSeed (pk_0) ∈ Seed_1`, proving `c1_probHonestGame0_eq_half` (`= 1/2`) and instantiating `c1_live_hop12_inst` / `c1_honest_live_qrom_inst` with zero fixed-view expectation collapse.
3. **Defeats C-2 counterexample:** Concrete 1-bit finite model (`M = 1, m = 1, q_KDF = 0, q_D = 1`) with `liveSimOracleFull` internally querying `H_ss` and `H_KDF`, proving consistent `matchCap = 1` / `+ q_D` accounting across `c2_live_game25_to_game275_inst` (`≤ 1/2`, not `0`), `c2_live_game275_to_game3_inst` (`= 0`), and `c2_probHonestGame3_eq_game3Gen_inst`.
4. **Classical ROM single-`matSeed` Game 0 + key-averaged DFR:** Instantiates `romWeak_unified_rom_inst` (`qD = 1`) showing `unifiedGame0Dist` genuinely invokes `decapU12Game0Comp` (with `z`/`H_fb` live), plus finite witnesses `romWeak_worstCase_dfr_false` (`1 > 1/2`) vs. `romWeak_keyAveraged_dfr_le_half` (`≤ 1/2`).
5. **Stage-1 CT real accumulators & coupled bridge:** Non-trivial non-`rfl` concrete output checks (`polyMapCT_nonzero_check`, `polyMulCT_nonzero_check`, `compressToR10CT_nonzero_check`) on real returned loop accumulators, plus `kopis768_stage1GameLeak_wired_eq` and `romWeak_leakage_augmented_rom_inst` wired directly to `(stage1U12CT ...).2` with zero uncoupled `actualLeak`/`hct` callbacks.

### 11.3 Wave 8 CI Gates, TrustBoundary & Red-Team Audit Summary (**PASS**)

| Gate / Metric | Status / Result |
|---|---|
| `lake build --wfail Xiphos MetaCheck CensusCheck` | **PASS** (`3,104` jobs, 0 errors, 0 warnings, **`10s`**) |
| `./scripts/check_endpoint_census.sh` | **PASS** (`202/202` endpoint declarations pinned) |
| `./scripts/check_csimp_census.sh` | **PASS** (`0` csimp) |
| `./scripts/check_no_umbrella_imports.sh` | **PASS** (`0` violations) |
| `./scripts/check_build_coverage.sh` | **PASS** (`3` targets; `lakefile.toml` & `.github/workflows/lean.yml` agree; `54/54` modules covered) |
| `python3 scripts/check_rust_vectors.py` | **PASS** (SHA-256 `a81e00db0d3b33c5ea32dbc3b1887545ec8dfc0a02e4e164609363363cae87b7`, 10 pks 992 B, 20 cts 1088 B, `vendor/kopis/src/{consts,pke,ser}.rs` checked; also passed with `--require-ref`) |
| `Xiphos/TrustBoundary.lean` tiered pins (Tier 0 / 1 / 2) | **`695` pins**: **`497` `assert_axioms`** (`T0=102, T1=58, T2=337`) + **`198` `assert_computable`** (`T0=57, T1=0, T2=141`), **`0` `+native`** |
| `Xiphos/TrustedDefs.lean` & `Xiphos/Meta/InhabitanceTests.lean` | `331` LOC (zero proofs) & `1,958` LOC (historical Wave 8 record; superseded by Wave 9 §12) |
| Independent red-team audit (`auditor-wave8`) | **PASS** — **`20/20`** fresh scratch mutation tests caught (`M01b`–`M19`; **122/122** cumulative Waves 1–8) |
| Docs & hygiene sweep (`sorry`, `axiom`, `native_decide`, `@[csimp]`, `/Users/`) | **PASS** (`0` forbidden tokens, `0` real `/Users/` paths, `0` missing `Xiphos.*` refs; `README.md`, `docs/apple-silicon-ct-report.md`, `benchmarks/` untouched) |

#### Wave 8 Read-Only Scratch Mutation Test Log (`20/20` Caught; `122/122` Cumulative Waves 1–8)

All 20 mutations were executed against isolated `/tmp/xiphos-w8-mut*` copies (cleaned up after verification; zero repo edits):

- `M01b` `Batch.lean` (drop `invId` check in `batchPhase2Checked`) — **CAUGHT** (`unsolved goals`)
- `M02` `Params.lean` (`DOMSEP_FALLBACK := 0x53`) — **CAUGHT** (`decide` failed)
- `M03` `Kopis/DFR.lean` (flip `+` → `-` on `eCm` in `dfrLinearForm`) — **CAUGHT** (not defeq)
- `M04` `Kopis/DFR.lean` (Kopis-768 single-coeff DFR `2^139 → 2^140`) — **CAUGHT** (proof failed)
- `M05` `Kopis/Spread.lean` (Kopis-768 ct spread `8704 → 8705`) — **CAUGHT** (proof failed)
- `M06` `Kopis/Bridge.lean` (drop `- encodeMsgTPoly` in `kopisMaskMsg`) — **CAUGHT** (`Type mismatch`)
- `M07` `Leakage/ConstantTime.lean` (`ctAndCT` → `branchIf` in `ctEqBytes`) — **CAUGHT** (`unsolved goals`)
- `M08` `Security/Unlinkability.lean` (drop `+ 1` `ms0 = ms1` term) — **CAUGHT** (`unsolved goals`)
- `M09` `Leakage/Stage1CT.lean` (discard `ck` accumulator in `polyMulCT`) — **CAUGHT** (`rewrite` failed)
- `M10b` `Leakage/SideChannelBridge.lean` (`stage1GameLeak := []`) — **CAUGHT** (`unsolved goals`)
- `M11` `QROM/FailingGracefully.lean` (`findDbCandidate?` list `→ []`) — **CAUGHT** (`Application type mismatch`)
- `M12` `QROM/FailingGracefully.lean` (`canonical_mFfpNg_kopis_no_cliff` `2^71 → 2^72`) — **CAUGHT** (`unsolved goals`)
- `M13` `QROM/InteractiveQROM.lean` (drop `|Seed|⁻¹` collision term) — **CAUGHT** (`linarith` failed)
- `M14` `Security/UnifiedROM.lean` (drop `+ qD` from `bDiv` in `game01FullErr`) — **CAUGHT** (`unsolved goals`)
- `M15b` `Security/UnifiedROM.lean` (tighten Xiphos-768 bound `2^-82 → 2^-84`) — **CAUGHT** (`unsolved goals`)
- `M15c` `Security/UnifiedROM.lean` (`2*(1 + 8*qH) → 2*(1 + 7*qH)`) — **CAUGHT** (`unsolved goals`)
- `M16` `QROM/LiveCapstone.lean` (drop `q.ctX = ctStar` guard in `liveSimOracleFull`) — **CAUGHT** (`unsolved goals`)
- `M17` `Meta/InhabitanceTests.lean` (`c1_probHonestGame0_eq_half` `1/2 → 0`) — **CAUGHT** (`change` failed)
- `M18` `Meta/InhabitanceTests.lean` (`c2_live_game25_to_game275_inst` `1/2 → 0`) — **CAUGHT** (`unsolved goals`)
- `M19` `Meta/InhabitanceTests.lean` (`polyMulCT_nonzero_check` coeff 0 `15 → 14`) — **CAUGHT** (`decide` failed)

#### Non-Blocking Audit Notes (`auditor-wave8`)

1. `honest_live_qrom_ind_cca2_u12_prob_le` accepts an arbitrary `msgEnum : List T.Msg` without an explicit completeness hypothesis (sound: any omitted failing message must still be discharged inside `W12`).
2. Generic `ctEq` in `Xiphos/Leakage/ConstantTime.lean` emits `[]` for tag compares, while `kopisStage1CTOps.ctEqCt` in `Xiphos/Leakage/Stage1CT.lean` is backed by instrumented `ctEqBytes`.

---

## 12. Wave 9: Committee R2 Remediation (`wave9-r2-remediation`, base `9366914`)

The authoritative per-finding table (all 16 items), full residual-assumptions ledger, list of unachieved items, and exact CI guarantees live in **[wave9-status.md](wave9-status.md)**. Summary of changes vs. `9366914`:

- **Mechanized counterexamples / separation witnesses added:**
  - `Xiphos.QROM.legacy_liveHop12_kdf_mismatch_unsat` and `Xiphos.QROM.legacy_liveHop12_coll_drop_unsat` (`LiveCapstone.lean:3640,3774`) — CF-01 contradictions in `9366914`.
  - `Xiphos.QROM.colliding_pke_simCandSsSet_ge_two` (`LiveCapstone.lean:3867`) — `matchCap = 1` false for colliding PKEs.
  - `Xiphos.Kopis.not_fixedKeySeededSpreadAssumptionA4_of_pos` (`Spread.lean:461`) — legacy A4 false for every `γ > 0` at `pk = ⟨0, 0⟩`.
  - `Xiphos.Security.const_genMat_hides_seed_from_matrix_view` (`Unlinkability.lean:535`) — matrix-only unlinkability hides `ρ`.
  - `Xiphos.Leakage.isCT_pure_accepts_secret_branch` (`ConstantTime.lean:455`) and `Xiphos.Leakage.vacuous_empty_contracts_leak_nil` (`SideChannelBridge.lean:352`) — `CTComp` / `Stage1LeafCTContracts` limits.
- **Closed internally / newly proved:** `hOwStep` eliminated (`live_game225_to_game25_ow_le`, `LiveCapstone.lean:2624`); `hMsgComplete` added (`:3376`); `decapU12Game0Comp_ofPrimitives_runTables_eq_deferredOrderDecap` (`Model.lean:489`); wire-PK `(ρ, b)` unlinkability (`adaptive_seeded_unlinkability_prob_le`, `xiphos_interactive_qrom_seeded_unlinkability_prob_le`); `kopis{768,1024}_pke_multi_key_fixed_msg_union_bound` (`DFR.lean:1085,1107`, `2⁻¹¹¹`/`2⁻¹³⁹`); `canonicalWeakFfp_recorded_hybrid_q1_inst` (`qD = 1`, `InhabitanceTests.lean:2548`); exact C-2 gap `c2_game25_vs_game275_gap_true` (`1/4`, `:1774`); `AeadCTBundle.ofPoly1305Bytes` (`Stage1CT.lean:75`); `EndpointCensus.lean` marker-scope docs; `TrustedDefs.lean` expanded & wrong docstrings fixed.
- **Still conditional / open (see [wave9-status.md](wave9-status.md) §2–§3):** `LiveHop12Witness` (C2/C3), no `qD ≥ 1` live capstone witness (`c1` is a `qD = 0` smoke test), `hMatchCap`, `honestCtCollProb` (in `compBit`), `AdmissibleKeySeededSpreadAssumptionA4` for real Kopis, `pkeMaxKeyDfr` / `δInd` = `2⁻¹³⁶`/`2⁻¹⁶⁵` (external assumptions), deterministic `H_kg`, seed-visible MLWR, unbounded `liveSimOracleFull`, and external `Stage1LeafCTContracts`.
- **CI gates (M-8):** `.github/workflows/lean.yml` pins `actions/checkout@11d5960a326750d5838078e36cf38b85af677262` (`v4.4.0`) and `leanprover/lean-action@841eaf6e2f0625d0822542fb7d8c2ebde453927c` (`v1.8.0`), and passes `--vectors-json vectors/xiphos768.json --require-ref` (tracked snapshot, SHA-256 pinned in `scripts/check_rust_vectors.py`, fail-closed).
- **Verified gates:** `lake build --wfail Xiphos MetaCheck CensusCheck` **PASS** (`3,104` jobs, 0 errors, 0 warnings; narrower `Xiphos.TrustedDefs CensusCheck MetaCheck` subset ran `3,102` jobs); `endpoint census: 215 endpoint declaration(s), all pinned.`; `csimp census: 0`; `build coverage: 54 module(s)`; `check_no_umbrella_imports.sh` **PASS**; `check_rust_vectors.py --vectors-json vectors/xiphos768.json --require-ref` **PASS** (`EXTERNAL-REF VERIFIED`).
- **`Xiphos/TrustBoundary.lean`:** **`736` pins** (`542 assert_axioms` [`T0=103, T1=79, T2=360`] + `194 assert_computable` [`T0=57, T1=0, T2=137`], `0 +native`; **`7` removed, `48` added** vs. `9366914`).
  - *Removed (7):* `Xiphos.Kopis.kopis768_xiphosDecap_xiphosEncap_zero_secrets`, `Xiphos.QROM.closure_fo_hss_omits_pkh_binding`, `Xiphos.QROM.matchDbKey?`, `Xiphos.QROM.findDivIndex?`, `Xiphos.QROM.closureFoSimReduction`, `Xiphos.QROM.InteractiveXiphosEnv.viewOf`, `Xiphos.QROM.InteractiveXiphosEnv.realDecapOracle`.
  - *Notable additions:* `Xiphos.QROM.recorded_hybrid_le_mFfpNg_indBound`, all Wave 9 counterexamples/separation witnesses, wire-PK unlinkability theorems, `xiphos{768,1024}_unified_rom_capstone_of_dfr`, `decapU12Game0Comp_ofPrimitives_runTables_eq_deferredOrderDecap`, `live_game225_to_game25_ow_le`, and `canonicalWeakFfp_recorded_hybrid_q1_inst`.

---

## 13. Wave 10: Honest QROM Rescope, Fable C2 Separation, `ffpGame` Pinning & External Survey (`wave10-qrom-rescope`, base `654844b`)

The authoritative per-workstream status table, residual-assumptions ledger, attempted-and-not-achieved list, and CI guarantees live in **[wave10-status.md](wave10-status.md)**. The external QROM survey (`spitters/CatCrypt-core` and `kpdemetriou/gamgee`) lives in **[wave10-external-qrom-survey.md](wave10-external-qrom-survey.md)**.

- **Final headline scope:** **Classical-ROM IND-CCA2 + Berik U-12** (`xiphos_unified_rom_ind_cca2_u12_prob_le`, `xiphos{768,1024}_unified_rom_capstone*`) and **wire-PK `(ρ, b)` unlinkability** (`adaptive_seeded_unlinkability_prob_le`, `xiphos_interactive_qrom_seeded_unlinkability_prob_le`, `xiphos{768,1024}_qrom_unlinkability_capstone`) are the headline results. The **live QROM IND-CCA2 + U-12 stack** is explicitly re-scoped as conditional, modular sub-reductions and external-parameter arithmetic checks.
- **Renames & rewirings:**
  - `live_hop12_zero_residual_prob_le` → `live_hop12_conditional_prob_le` (`LiveCapstone.lean:2475`)
  - `xiphos{768,1024}_live_qrom_ind_cca2_u12_capstone` → `xiphos{768,1024}_live_qrom_ind_cca2_u12_conditional_of_hop12` (`QROM/Capstones.lean:311,347`)
  - `xiphos{768,1024}_qrom_finite_security` → `xiphos{768,1024}_qrom_stat_overhead_arith` (`:490,522`)
  - `xiphos768_hhm22_escapes_hhk17_cliff_capstone` → `xiphos768_hhm22_vs_hhk17_conditional_arith` (`:460`)
  - `kopis{768,1024}_qrom_spread_bridge` → `kopis{768,1024}_randmat_cbd_helper` (`:114,127`)
  - `xiphos{768,1024}_qrom_unlinkability_capstone` (`:395,414`) rewired to `xiphos_interactive_qrom_seeded_unlinkability_prob_le` (wire-PK `(ρ, b)`, no `unlinkGenMatAdv`).
  - Unused decorative `hMsgComplete` dropped from `honest_live_qrom_ind_cca2_u12_prob_le` (`:3498`) and `QROM/Capstones.lean` (holds for any fixed `msgEnum`).
- **Fable C2 & `ffpGame` / C3:**
  - Mechanized `Xiphos.QROM.legacy_liveHop12_c2_gap_unsat` (`LiveCapstone.lean:4035`, distributional hypotheses; anti-vacuity witnessed by concrete `2`-query adversary `legacy_liveHop12_c2_gap_hyps_sat` at `:4160` after `auditor-wave10` caught pointwise vacuity) refuting the statistical-only bridge between `honestGame1Tables` and `honestGame3Tables`. Separated into explicit unreduced `εTable13` and `εTable32` (outside `liveQromStatOverhead`).
  - Added `Xiphos.QROM.canonicalMFfpNgGameOfCfg` (`:2156`), pinned `LiveHop12Witness.ffpGame` (`:2437`) and `kdfG`/`kdfH` (`programHKdf`/`ctx.hKdf`), and added `Xiphos.Meta.InhabitanceTests.c1_ffpGame_pinned_eq` (`InhabitanceTests.lean:1441`). Remaining C3 witness-chosen fields and `εTable13`/`εTable32` stay open; `c1` stays a `qD = 0` structural smoke test.
- **Verified gates & `Xiphos/TrustBoundary.lean`:** `lake build --wfail Xiphos MetaCheck CensusCheck` **PASS** (`3,104` jobs, 0 errors, 0 warnings); `endpoint census: 208 endpoint declaration(s), all pinned.`; `csimp census: 0`; `build surface: 3 target(s)`; `build coverage: 54 module(s)`; `check_no_umbrella_imports.sh` **PASS**; `check_rust_vectors.py --vectors-json vectors/xiphos768.json --require-ref` **PASS** (`EXTERNAL-REF VERIFIED`). Pins: **`751`** (`557 assert_axioms` [`T0=104, T1=77, T2=376`] + `194 assert_computable` [`T0=57, T1=0, T2=137`], `0 +native`; `13` renamed/removed, `28` added vs. `654844b`, net `+15`).

