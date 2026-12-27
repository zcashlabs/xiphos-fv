# Xiphos Formal Verification (`xiphos-fv`)

Machine-checked Lean 4 (`v4.35.0`) formal verification of **Xiphos: Diversifiable Kopis** (`docs/draft-str4d-xiphos.md`) and its hybrid post-quantum Zcash integration (`docs/draft-str4d-full-pq-privacy.md`), built on the `MultiOracleComp` random-oracle framework and trust-discipline infrastructure ported from `zcash/pqzcash`.

## Verification Status

| Metric | Value |
|---|---|
| Lean Toolchain | `leanprover/lean4:v4.35.0` (Mathlib `v4.35.0`, surgical imports only) |
| Library Modules | **22** non-test modules (**26** total modules covered by default targets, ~13,151 LOC) |
| Theorems / Lemmas | **330** |
| `sorry` / Bespoke `axiom` / `native_decide` / `@[csimp]` | **0** / **0** / **0** / **0** |
| Direct Trust Boundary Pins (`Xiphos/TrustBoundary.lean`) | **135** (`96 assert_axioms` + `39 assert_computable`) |
| Deliverable Endpoints (`_prob_le` / `_error_bound` / `_finite_security` / `_capstone`) | **44 / 44** directly pinned (`Xiphos/CensusCheck.lean`) |
| Independent Audit & Mutation Testing | **Signed off** ([docs/audit-report.md](docs/audit-report.md), 6/6 scratch mutation tests failed as expected) |

## Repository & Module Map

### Random Oracle & Trust Infrastructure
- **`Xiphos/Oracle/Comp.lean`**, **`Xiphos/Oracle/Random.lean`**: `MultiOracleComp`, `QueryBound`, non-fabricable `Collision`/`ProjCollision`, `runRandom`, `hits_prob_le`, `collision_prob_le`, `event_prob_le_of_hit`, `event_prob_le_of_collision`.
- **`Xiphos/Meta/AxiomCheck.lean`**, **`Xiphos/Meta/EndpointCensus.lean`**, **`Xiphos/TrustBoundary.lean`**, **`Xiphos/CensusCheck.lean`**: kernel-level axiom and computability assertions (`assert_axioms`, `assert_computable`, `assert_endpoint_census`).

### Protocol & Algebraic Core
- **`Xiphos/Params.lean`**: Abstract `XiphosParams`, concrete `xiphos768Params` (`n=256, ℓ=3, q=2^13, p=2^10, T=2^4, μ=8, divLen=11, sk=32, pk=992, ct=1088`) and `xiphos1024Params` (`ℓ=4, T=2^6, μ=6, pk=1312, ct=1472`), Kopis/Xiphos `DOMSEP` constants (`0x01..0x06`, `0x51..0x54`) with pairwise distinctness and RFC 9861 validity, and **Finding F-01** (`DOMSEP_KGEXPAND` collision & separation lemmas).
- **`Xiphos/Kopis/Ring.lean`**, **`Xiphos/Kopis/PKE.lean`**: Computable negacyclic polynomial ring `R_m = ZMod m[X]/(X^n+1)`, module operations, transpose identity `(Aᵀ * s) ⋅ s' = s ⋅ (A * s')`, exact Kopis rounding (`CompressToR10`, `CompressToRt`, `DecodeMsg`), exact deterministic noise decomposition, **Kopis PKE correctness** under `|pkeNoiseP| < p/4` (and `|pkeNoiseQ| < q/4`), plus an unconditional zero-secret non-vacuity witness.
- **`Xiphos/Spec.lean`**: Executable Xiphos KEM model (`XiphosExpandSecretKey`, `XiphosDerivePublicKey`, `XiphosSkToPk`, `XiphosEncap`, `XiphosPkeDecrypt`, `XiphosDecap`), functional correctness, unconditional fallback trace on closure error, and F-02/F-04 re-encryption rejection theorems.
- **`Xiphos/Batch.lean`**: Batch decapsulation with all three reuse boundaries (`ExpandedSk`, `PreparedCt`, `TrialPhase1State` keyed by `TrialId`), exact equivalence to scalar `XiphosDecap`, and **cross-trial isolation** (preventing a hit on output `i` from validating output `j`).
- **`Xiphos/U12.lean`**: **Berik U-12** deferred note checks (`Stage1` constant-time AEAD + FO check → `Stage2` `checkNote`) vs. the drafted pre-validation order, proving exact final-result equivalence and the exact Stage-1 validity characterization (`reachedStage2 ↔ AEAD ok ∧ FO valid`).

### Security Reductions, Capstones & Fixtures
- **`Xiphos/Security/Model.lean`**: Indexed 7-oracle ROM family (`H_div, H_ct, H_ss, H_fb, H_pk, H_FO, H_KDF`), `M`-diversifier IND-CCA2 + U-12 game where classical **`ivk_c` is explicitly given to the adversary** (post-quantum ECDLP compromise), and the 3-outcome decryption oracle `O_Dec^{U12}` (`botStage1 | botStage2 | note`).
- **`Xiphos/Security/Game01.lean`**: Game 0 → Game 1 (replacing `H_div(mat_seed || d_j)` and `H_fb(z || cth)` with independent uniform seeds), computable `game01Reduction` returning non-fabricable `Game01Break`, and bound `(q_div + q_fb) / |Seed|` (`2 q_H / 2^256`).
- **`Xiphos/Security/Game12.lean`**: Game 1 → Game 2 secret-free decryption simulator `simDecapU12` (zero access to `s`), computable `game12Reduction`/`game12CcaReduction` returning non-fabricable `Game12Break` (`ctCollision`, `pkCollision`, `unpubBreak`, `forgeBreak`, `dfrWitness`), adaptive hop bound `game12_hop_prob_le`, and **Theorem 1 (`u12_zero_s_leakage_prob_le`)** proving zero additional bits leaked about `s` from U-12's `botStage2` vs `note` observable even when the adversary holds `ivk_c`.
- **`Xiphos/Security/MLWR.lean`**: Multi-Sample Decision-MLWR (`768 M` samples for Xiphos-768, `1024 M` for Xiphos-1024), AEAD IND-CPA, `M`-key OW-CPA, and the **one-shot tight `M`-diversifier reduction** (zero factor-of-`M` hybrid loss).
- **`Xiphos/Security/Game234.lean`**: Game 2 → Game 3 (tight classical-ROM `H_ss`/`H_FO` query extraction to `M`-key OW-CPA) and Game 3 → Game 4 (one-shot `M`-block MLWR key replacement + single-secret ciphertext MLWR → AEAD IND-CPA).
- **`Xiphos/Security/Unlinkability.lean`**: Diversified public-key unlinkability (both general `M`-key and the draft's 3-key game) via two one-shot Decision-MLWR hops with zero factor-of-`M` loss, information-theoretic ideal-game advantage `0`, and formalization of the **Finding F-01** linkability break if `mat_seed` leaks.
- **`Xiphos/Security/QROMBounds.lean`**: Algebraic **QROM DFR crossover theorem** (`8 q_H^2 δ ≤ 8 q_H √δ ↔ q_H ≤ δ^{-1/2}`) and exact numerical evaluations for Xiphos-768 (`δ = 2^-136`, crossover `2^68`) and Xiphos-1024 (`δ = 2^-165`, crossover `2^82 √2`).
- **`Xiphos/Fixtures/Vectors.lean`**: Constructive pinning of Xiphos-768/Hybrid-Orchard wire sizes, Berik's 6 `reject-after-closure-success` F-02 scenarios, F-04 `note-after-decrypt-0`, and U-12 `botStage2` behavior.
- **`Xiphos/Capstones.lean`**: Deployed-parameter capstones (`M = 10^6`, `2^256`, `2^136`, `2^165`, `q_H = 2^48 / 2^64`, `q_D = 2^32 / 2^40`) tied to generic theorems by explicit censused bridge equations.

## Explicit Scope & Residual Boundaries

All unproven or external assumptions are stated explicitly in theorem hypotheses and documented in [docs/audit-report.md](docs/audit-report.md):
- **Cryptographic assumptions:** Multi-Sample Decision-MLWR (`768 M` / `1024 M` samples), AEAD IND-CPA and integrity, Kopis honest DFR (`2^-136` / `2^-165`) and ciphertext spreadness, and `mat_seed` confidentiality (Finding F-01).
- **Classical ROM vs. QROM:** Oracle reductions live in the classical ROM (`MultiOracleComp`); `Xiphos/Security/QROMBounds.lean` evaluates published QROM FO DFR formulas algebraically and does not formalize quantum superposition oracle semantics.
- **Wiring & extraction boundaries:** `Xiphos/Capstones.lean` bundles per-hop security bounds over separate per-hop adversary parameters (`A01`, `A12`, `A2`); unifying them under one end-to-end `CcaAdversary` triangle inequality, wiring `Xiphos.Kopis.PKE` + byte packing directly into `XiphosAlg`/`MKeyPkeScheme`, and extracting the Rust prototype (`ref/xiphos-zcash-prototype`) remain explicit future boundaries.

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

A zero-dependency Python 3 dashboard lives in `dashboard/server.py` and `dashboard/index.html`:

```bash
python3 dashboard/server.py
# Open http://localhost:8765
```
