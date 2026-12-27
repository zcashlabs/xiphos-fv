# Xiphos Formal Verification (`xiphos-fv`)

Machine-checked Lean 4 (`v4.35.0`) formal verification of **Xiphos: Diversifiable Kopis** (`docs/draft-str4d-xiphos.md`) and its hybrid post-quantum Zcash integration (`docs/draft-str4d-full-pq-privacy.md`), covering both the **Classical Random Oracle Model** (`MultiOracleComp` ported from `zcash/pqzcash`) and a **Finite-Dimensional Hilbert-Space Quantum Random Oracle Model (QROM)** (AHU19 O2H, Zhandry/CFHL21/DFMS22 Compressed Oracles & Online Extraction, and HHM22 *"Failing gracefully"* + DFMS22 Explicit-Reject Closure-FO).

## Verification Status (Wave 1 + Wave 2)

| Metric | Value |
|---|---|
| Lean Toolchain | `leanprover/lean4:v4.35.0` (Mathlib `v4.35.0`, surgical imports only) |
| Library Modules | **34** non-test modules (**38** total modules covered by default targets, ~29,438 LOC) |
| Theorems / Lemmas | **816** |
| `sorry` / Bespoke `axiom` / `native_decide` / `@[csimp]` | **0** / **0** / **0** / **0** |
| Direct Trust Boundary Pins (`Xiphos/TrustBoundary.lean`) | **368** (`244 assert_axioms` + `124 assert_computable`) |
| Deliverable Endpoints (`_prob_le` / `_error_bound` / `_finite_security` / `_capstone`) | **110 / 110** directly pinned (`Xiphos/CensusCheck.lean`) |
| Independent Red-Team Audit & Mutation Testing | **Signed off** ([docs/audit-report.md](docs/audit-report.md), **16/16** scratch mutation tests failed as expected) |
| Drop-in ZIP Security Analysis | [docs/xiphos-security-analysis.md](docs/xiphos-security-analysis.md) (all cited `Xiphos.*` declarations typechecked) |

## Repository & Module Map

### Random Oracle & Trust Infrastructure
- **`Xiphos/Oracle/{Comp,Random}.lean`**: `MultiOracleComp`, `QueryBound`, non-fabricable `Collision`/`ProjCollision`, `runRandom`, `hits_prob_le`, `collision_prob_le`, `event_prob_le_of_hit`, `event_prob_le_of_collision`.
- **`Xiphos/Meta/{AxiomCheck,EndpointCensus}.lean`**, **`Xiphos/TrustBoundary.lean`**, **`Xiphos/CensusCheck.lean`**: kernel-level axiom and computability assertions (`assert_axioms`, `assert_computable`, `assert_endpoint_census`).

### Kopis Algebraic, Serialization, Spread & Concrete Bridge Core
- **`Xiphos/Params.lean`**: Abstract `XiphosParams`, concrete `xiphos768Params` / `xiphos1024Params`, Kopis/Xiphos `DOMSEP` distinctness & RFC 9861 range, and **Finding F-01** `DOMSEP_KGEXPAND` collision/separation lemmas.
- **`Xiphos/Kopis/{Ring,PKE}.lean`**: Computable negacyclic ring `R_m = ZMod m[X]/(X^n+1)`, transpose identity, exact `CompressToR10`/`CompressToRt`/`DecodeMsg` error bounds, exact Kopis PKE correctness (`|pkeNoiseP| < p/4` and `|pkeNoiseQ| < q/4`), and an unconditional zero-secret non-vacuity witness.
- **`Xiphos/Kopis/Serialize.lean`**: Exact little-endian 10/4/6/1-bit packing bijections matching `vendor/kopis/src/ser.rs` (differential-checked against real `vectors/xiphos768.json`), proving **every 992-byte string is a valid Kopis-768 `pk_d`** (`kopis768_every_992_byte_pk_valid`) and every 1,312-byte string is a valid Kopis-1024 `pk_d`.
- **`Xiphos/Kopis/Spread.lean`**: Centered Binomial Distribution `CBD_8` / `CBD_6` peak probabilities (`70/256`, `20/64`), ephemeral secret min-entropy lower bounds (**1,436 bits** for Kopis-768, **1,718 bits** for Kopis-1024), uniform ciphertext collision floors (`2^-7680` / `2^-10240`), and 1-block MLWR-to-spread reduction.
- **`Xiphos/Kopis/Bridge.lean`**: Exact `CompressToRt` message-masking commutation (`compressToRT_sub_encodeMsgPoly`) and `kopis_maskMsg_bijective`, constructing concrete `XiphosPrimitives` and `MKeyPkeScheme` instances directly from `Xiphos.Kopis.PKE` + `Xiphos.Kopis.Serialize`.

### Xiphos Protocol, Batching, U-12 & Fixtures
- **`Xiphos/Spec.lean`**: Executable Xiphos KEM (`XiphosExpandSecretKey`, `XiphosDerivePublicKey`, `XiphosSkToPk`, `XiphosEncap`, `XiphosPkeDecrypt`, `XiphosDecap`), correctness, unconditional fallback trace, and F-02/F-04 rejection theorems.
- **`Xiphos/Batch.lean`**: Batch decapsulation across all three reuse boundaries (`ExpandedSk`, `PreparedCt`, `TrialPhase1State` keyed by `TrialId`), exact scalar equivalence, and cross-trial isolation.
- **`Xiphos/U12.lean`**: Berik U-12 deferred note checks (`Stage1` AEAD + FO → `Stage2` `checkNote`) vs. drafted pre-validation order equivalence and exact Stage-1 FO validity invariant.
- **`Xiphos/Fixtures/Vectors.lean`**: Constructive pinning of Xiphos-768/Hybrid-Orchard wire sizes, Berik's 6 `reject-after-closure-success` F-02 scenarios, F-04 `note-after-decrypt-0`, and U-12 `botStage2`.

### Classical ROM & Multi-Sample MLWR Security Reductions
- **`Xiphos/Security/{Model,Game01,Game12}.lean`**: 7-oracle `MultiOracleComp` model exposing classical `ivk_c`, computable reductions returning non-fabricable `Game01Break` / `Game12Break`, secret-free simulator `simDecapU12`, and **Theorem 1 (`u12_zero_s_leakage_prob_le`)**.
- **`Xiphos/Security/{MLWR,Game234,Unlinkability}.lean`**: One-shot tight `M`-diversifier Multi-Sample Decision-MLWR (`768 M` / `1024 M` samples, zero factor-of-`M` loss), Games 2 → 3 → 4 to AEAD IND-CPA, `M`-key and 3-key draft unlinkability, and formal F-01 linkability break.
- **`Xiphos/Security/UnifiedROM.lean`**: Single `UnifiedCcaAdversary` chained end-to-end across Games 0 → 1 → 2 → 3 → 4 via one `pmfDist` triangle inequality (including explicit 1-ciphertext AEAD INT-CTXT for `ctX = ct*` queries), with deployed capstones `xiphos768_unified_rom_capstone` and `xiphos1024_unified_rom_capstone`.
- **`Xiphos/Security/QROMBounds.lean`** & **`Xiphos/Capstones.lean`**: Algebraic QROM DFR crossover (`8 q_H^2 δ ≤ 8 q_H √δ ↔ q_H ≤ δ^{-1/2}`) and deployed classical-ROM capstones.

### Full Quantum Random Oracle Model (QROM) Library & Xiphos QROM IND-CCA2
- **`Xiphos/QROM/{Hilbert,Oracle,O2H}.lean`**: Finite-dimensional `EuclideanSpace ℂ` Hilbert space, unitary/projector algebra, superposition XOR / `BitVec` oracles, Standard O2H (`2 √(q · sumFindProb)`), **AHU19 Semi-Classical O2H (`semiclassical_o2h_prob_le`)**, and quantum hidden-point / hidden-prefix search bounds (`2 q / √|Seed|`, `2 q / 2^128`).
- **`Xiphos/QROM/{WalshHadamard,CompressedOracle}.lean`**: Walsh–Hadamard unitary & Fourier shift, Zhandry `StdDecomp` / `CompO`, **purification equivalence (`compressed_oracle_equiv_uniform`)**, database-size invariant, **CFHL21/DFMS22 operator-norm commutator bound (`2√2 √(Γ_R / 2^m)`)**, **Zhandry quantum collision bound (`8 q^3 / 2^m`)**, and **DFMS22 straight-line online extraction (`online_extract_error_bound`)**.
- **`Xiphos/QROM/{FailingGracefully,XiphosQROM,Capstones}.lean`**: Multi-Key Non-Generic Find-Failing-Plaintext (`M-FFP-NG`), explicit-reject Closure-FO decryption simulator (`qrom_closure_fo_sim_prob_le`, proving why omitting `pkh_d` from `H_ss(m || cth)` stays QROM-IND-CCA secure via `H_ct` binding), **QROM Theorem 1 (`qrom_u12_zero_s_leakage_prob_le`)**, full single-adversary chained **QROM IND-CCA2 + Berik U-12 (`qrom_ind_cca2_u12_prob_le`)**, **QROM unlinkability (`qrom_unlinkability_prob_le`)**, and deployed Xiphos-768/1024 QROM capstones (`xiphos768_hhm22_escapes_hhk17_cliff_capstone` demonstrating escape from HHK17's `2^-5` cliff at `q_H = 2^64`).

## Explicit Scope & Residual Boundaries

All external assumptions and remaining boundaries are stated explicitly in theorem hypotheses and logged in [docs/audit-report.md](docs/audit-report.md) and [docs/xiphos-security-analysis.md](docs/xiphos-security-analysis.md):
- **Cryptographic assumptions:** Multi-Sample Decision-MLWR (`768 M` / `1024 M` samples), Multi-Key Non-Generic `M-FFP-NG` + key-independent `ε_{δ_ik}` + ciphertext `γ`-spread, AEAD (Q-)IND-CPA / INT-CTXT / integrity, Kopis honest DFR (`2^-136` / `2^-165`), `mat_seed` confidentiality (Finding F-01), and Stage-1 constant-time execution.
- **Remaining formalization boundaries:** (1) In QROM, `O2H`, `CompressedOracle`, `MLWR`, `Unlinkability`, and `AEAD` bounds are discharged directly in Lean, while the interactive 7-oracle-to-single-oracle projection and multi-query `q_D`-query HHM22/DFMS22 hybrid-lift inequalities (`QromClosureFoHybrid.hExtStep`, `hFfpStep`) are explicit structured hypotheses; (2) automated Rust-to-Lean code extraction (e.g., Aeneas) and exact CBD tail DFR computation (`2^-136` / `2^-165`) remain outside the Lean model.

## Reproducing All Verification Gates

```bash
export PATH="$HOME/.elan/bin:$PATH"
lake build --wfail
bash scripts/check_endpoint_census.sh
bash scripts/check_csimp_census.sh
bash scripts/check_no_umbrella_imports.sh
bash scripts/check_build_coverage.sh
```

## Live Observability Dashboard

```bash
python3 dashboard/server.py
# Open http://localhost:8765
```
