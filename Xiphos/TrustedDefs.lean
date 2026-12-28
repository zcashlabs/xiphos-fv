module

public import Xiphos.Params
public import Xiphos.Batch
public import Xiphos.U12
public import Xiphos.Kopis.Spread
public import Xiphos.Kopis.Bridge
public import Xiphos.Kopis.DFR
public import Xiphos.Security.Model
public import Xiphos.Security.Game12
public import Xiphos.Security.MLWR
public import Xiphos.Security.UnifiedROM
public import Xiphos.Capstones
public import Xiphos.QROM.FailingGracefully
public import Xiphos.QROM.InteractiveQROM
public import Xiphos.QROM.CandidateExtraction
public import Xiphos.QROM.HonestExperiment
public import Xiphos.QROM.LiveCapstone
public import Xiphos.QROM.Capstones
public import Xiphos.Leakage.SideChannelBridge

@[expose] public section

/-!
# Xiphos Trusted Definitions & Single-File Audit Entrypoint

This file is the **zero-proof, single-file TCB audit entrypoint** for the Xiphos formalization.
It re-exports (via transparent `abbrev` aliases) every definition, bridge, cryptographic
assumption, canonical Game 0 experiment, and headline theorem statement that an external auditor
needs to inspect to verify that the proved theorems mean what the documentation claims.

Contains **no `sorry`, no bespoke `axiom`, no `native_decide`, and no proof bodies**.

## Reading Guide

1. **Protocol & `Spec ↔ Model` Bridge** — core types, primitive record, Berik U-12 deferred-order
   decapsulation, and checked batch decapsulation with `CompletionId`.
2. **Concrete Seeded Kopis-768 / Kopis-1024** — deployed parameter sets, multi-key PKE schemes,
   and byte codecs (`992`/`1088` bytes for 768; `1312`/`1472` bytes for 1024).
3. **Named Cryptographic Assumptions** — explicit residual assumptions that are *not* discharged
   inside the Lean model: MLWR, AEAD IND-CPA/INT-CTXT, XOF pseudorandomness for `genMat` and
   `genSecret`, Assumption A4 fixed-key seeded spreadness, Kopis DFR coefficient-independence
   `hmarg`, key-averaged HHK17 δ-correctness, HHM22 `CanonicalMFfpNgGame`, and shallow
   `Stage1LeafCTContracts`.
4. **Canonical ROM & QROM Game 0** — the real single-`matSeed` classical-ROM Game 0, the honest
   live Hilbert-space QROM Game 0, the keys-first candidate extractor, the live classical-`H_KDF`
   simulator oracle, and the coupled Stage-1 leakage experiments.
5. **Headline Theorems** — transparent aliases for every headline ROM, QROM, unlinkability,
   HHM22 no-cliff, and constant-time leakage-transfer endpoint (all directly pinned in
   `Xiphos/TrustBoundary.lean`).

## Explicit Scope Boundaries

- **Selective challenge scope**: In the ROM/QROM IND-CCA2 games, `(pt0, pt1, challengeIdx, epkStar)`
  are fixed in configuration (`UnifiedConfig` / `HonestQromConfig`) rather than chosen adaptively
  by the adversary.
- **Classical vs. Quantum ROM**: `xiphos_unified_rom_*` and `xiphos*_unlinkability_capstone` are
  classical-ROM theorems; QROM security is proved in `honest_live_qrom_ind_cca2_u12_prob_le` and
  `xiphos_interactive_qrom_unlinkability_prob_le`.
- **Shallow CT trace model**: `CTComp` models algorithmic control flow and buffer offsets
  (`BufferId`) plus explicit trusted primitive leaf contracts (`Stage1LeafCTContracts`); Rust/LLVM
  constant-time preservation is audited externally (15-config LLVM IR taint audit and Apple Silicon
  `dudect`/`DIT` harnesses).
- **Non-discharged seeded spreadness**: `kopisRandMatCbdCtHelper` is a random-matrix CBD helper
  and does *not* discharge fixed-key `H_FO`-seed spreadness (`FixedKeySeededSpreadAssumptionA4`).
-/

namespace Xiphos.TrustedDefs

/-! ## 1. Protocol & `Spec ↔ Model` Bridge -/

/-- Abstract carrier record defining every domain/codomain type used across the classical-ROM,
QROM, and leakage models (`SecretVec`, `Seed`, `Msg`, `Div`, `Pk`, `Ct`, `SharedSecret`, `PkHash`,
`CtHash`, `FoRand`, `AeadKey`, `AeadCt`, `ClassicalSS`, `Epk`, `Note`, etc.). -/
abbrev XiphosTypes := Xiphos.Security.XiphosTypes

/-- Concrete algorithmic specification record over `XiphosTypes`, bundling key derivation,
seeded PKE encryption/decryption, AEAD encrypt/decrypt, and classical KEM operations. -/
abbrev XiphosAlg := @Xiphos.Security.XiphosAlg

/-- Bridge constructor building a `Xiphos.Security.XiphosAlg` directly from the executable
protocol specification `Xiphos.Spec.XiphosPrimitives`. -/
abbrev XiphosAlg_ofPrimitives := @Xiphos.Security.XiphosAlg.ofPrimitives

/-- Berik U-12 deferred-order two-stage decapsulation specification (`botStage1 | botStage2 | note`).
Stage 1 performs only public/FO-independent work; Stage 2 checks FO validity and unseals the note. -/
abbrev DeferredOrderDecap := @Xiphos.U12.DeferredOrderDecap

/-- Model-level Berik U-12 decapsulation function parameterized by `XiphosAlg`, secret key `s`,
master seed `ms`, fallback seed `z`, and the 7 random oracle tables. -/
abbrev decapU12With := @Xiphos.Security.decapU12With

/-- **Exact `Spec ↔ Model` Bridge Theorem**: `decapU12With` instantiated with
`XiphosAlg.ofPrimitives` equals `DeferredOrderDecap` on all inputs and oracle transcripts. -/
abbrev decapU12With_ofPrimitives_eq_deferredOrderDecap :=
  @Xiphos.Security.decapU12With_ofPrimitives_eq_deferredOrderDecap

/-- Batch Phase 2 decapsulation tagged with `CompletionId` to prevent cross-trial and
cross-invocation mispairing (Finding M-03). -/
abbrev batchPhase2Checked := @Xiphos.Batch.batchPhase2Checked

/-- Unique completion tag `TrialId KeyId CtId × InvId` pairing each batch Phase 2 completion
with both its originating trial and its specific invocation (Finding M-03). -/
abbrev CompletionId := @Xiphos.Batch.CompletionId

/-! ## 2. Concrete Seeded Kopis-768 / Kopis-1024 -/

/-- Deployed Kopis-768 parameter set (`n = 256`, `ℓ = 3`, `q = 8192`, `p = 1024`, `t = 4`,
`T = 16`, `h1 = 4`, `h2 = 228`, `μ = 8`, `pkSize = 992`, `ctSize = 1088`).
Canonical upstream name: `Xiphos.xiphos768Params`. -/
abbrev kopis768Params := Xiphos.xiphos768Params

/-- Deployed Kopis-1024 parameter set (`n = 256`, `ℓ = 4`, `q = 8192`, `p = 1024`, `t = 6`,
`T = 64`, `h1 = 4`, `h2 = 252`, `μ = 6`, `pkSize = 1312`, `ctSize = 1472`).
Canonical upstream name: `Xiphos.xiphos1024Params`. -/
abbrev kopis1024Params := Xiphos.xiphos1024Params

/-- Concrete multi-key Kopis-768 PKE scheme instantiated with `cbdSecretPMF xiphos768Params`. -/
noncomputable abbrev kopis768MKeyPkeScheme := Xiphos.Kopis.kopis768MKeyPkeScheme

/-- Concrete multi-key Kopis-1024 PKE scheme instantiated with `cbdSecretPMF xiphos1024Params`. -/
noncomputable abbrev kopis1024MKeyPkeScheme := Xiphos.Kopis.kopis1024MKeyPkeScheme

/-- Bijective public-key encoder mapping `(matSeed, vecB)` to `Bytes params.pkSize`
(`992` bytes for Kopis-768, `1312` bytes for Kopis-1024). -/
abbrev kopisEncodePk := @Xiphos.Kopis.kopisEncodePk

/-- Bijective ciphertext encoder mapping `(vecBPrime, cm)` to `Bytes params.ctSize`
(`1088` bytes for Kopis-768, `1472` bytes for Kopis-1024). -/
abbrev kopisEncodeCt := @Xiphos.Kopis.kopisEncodeCt

/-- Concrete Kopis-768 serialization codec (`992`-byte pk, `1088`-byte ct). -/
abbrev kopis768Codec := Xiphos.Kopis.kopis768Codec

/-- Concrete Kopis-1024 serialization codec (`1312`-byte pk, `1472`-byte ct). -/
abbrev kopis1024Codec := Xiphos.Kopis.kopis1024Codec

/-- Kopis key-generation Decision-MLWR configuration (`Aᵀ s` rounded mod `p`). -/
abbrev kopisKeyMlwrConfig := @Xiphos.Kopis.kopisKeyMlwrConfig

/-- Kopis encryption Decision-MLWR configuration (`A s'` rounded mod `p`). -/
abbrev kopisEncVecMlwrConfig := @Xiphos.Kopis.kopisEncVecMlwrConfig

/-! ## 3. Named Cryptographic Assumptions (Explicit Residual Trust Surface) -/

/-- **XOF Sampler Pseudorandomness Advantage**: distinguishing advantage between a seeded
deterministic sampler (e.g., `genSecret : T.FoRand → EncSecret`) and its idealized distribution
(`encSecretDist`). Carried explicitly in ROM and QROM bounds (CF-04). -/
noncomputable abbrev samplerDistAdvantage := @Xiphos.Security.samplerDistAdvantage

/-- **Matrix-Expansion XOF Advantage**: distinguishing advantage between `M` matrices expanded
via `genMat : T.Seed → Matrix` from uniform seeds and `M` independent uniform matrices.
Carried explicitly in ROM and QROM unlinkability and MLWR hops (CF-04, CF-06). -/
noncomputable abbrev genMatDistAdvantage := @Xiphos.Security.genMatDistAdvantage

/-- **Decision-MLWR Distinguishing Advantage** over `M` matrix-vector blocks. -/
noncomputable abbrev mlwrAdvantage := @Xiphos.Security.mlwrAdvantage

/-- **AEAD One-Time IND-CPA Distinguishing Advantage** (Game 4 residual). -/
noncomputable abbrev aeadIndCpaAdvantage := @Xiphos.Security.aeadIndCpaAdvantage

/-- **AEAD Integrity of Ciphertexts (INT-CTXT) Advantage** (used in challenge-guard hops). -/
noncomputable abbrev aeadIntCtxtAdvantage := @Xiphos.Security.aeadIntCtxtAdvantage

/-- **Assumption A4 — Fixed-Key Seeded PKE `γ`-Spreadness (`γ ≤ 255`)**:
explicit named assumption bounding the max ciphertext collision probability under uniform
`H_FO` randomness seeds for a fixed honest public key. Distinct from the random-matrix CBD
helper `Xiphos.Kopis.kopisRandMatCbdCtHelper` (CF-08). -/
abbrev FixedKeySeededSpreadAssumptionA4 := @Xiphos.Kopis.FixedKeySeededSpreadAssumptionA4

/-- Predicate stating that a seeded PKE encryption algorithm is `γ`-spread under uniform
256-bit `H_FO` randomness seeds (`max_{pk, m, ct} Pr_r[Enc(pk, m; r) = ct] ≤ 2⁻ᵞ`, `γ ≤ 256`). -/
abbrev IsSeededPkeGammaSpread := @Xiphos.Kopis.IsSeededPkeGammaSpread

/-- **Kopis DFR Coefficient-Independence Assumption (`hmarg`)**:
explicit independence/marginal assumption on the inner-product and rounding-error terms of the
exact deterministic noise linear form `Xiphos.Kopis.pkeNoiseQ_coeff_eq_dfrLinearForm`, isolating
what the discrete Chernoff/MGF bounds (`2⁻¹³⁶` for 768, `2⁻¹⁶⁵` for 1024) rest on (CF-12). -/
abbrev KopisDfrIndependenceAssumption := @Xiphos.Kopis.KopisDfrIndependenceAssumption

/-- **Per-Key Worst-Case-Over-Messages HHK17 DFR Quantity**:
`max_{(d, pk_j)} max_m Pr_{r}[Dec(s, pk_j, Enc(pk_j, m; r)) ≠ m]`.
In the unified ROM bounds, this is **key-averaged** over `(s, rho)` (H-03 / H-04) rather than
demanding worst-case-over-all-keys correctness. -/
noncomputable abbrev pkeMaxKeyDfr := @Xiphos.Security.pkeMaxKeyDfr

/-- **Canonical Multi-Key HHM22 Non-Generic Failure-Finding Game**:
samples two independent honest key families (`pubDist.prod keyDist`), exposes only `pubOf`,
and tests against the actual PKE decryption-failure predicate. Swapped expectation over
`indDist` yields `(qD + 1) * δInd` with no `8 q_FO² G(t)` cliff (CF-07, H-02, M-05). -/
abbrev CanonicalMFfpNgGame := @Xiphos.QROM.CanonicalMFfpNgGame

/-- **Explicit Trusted Constant-Time Leaf Contracts**:
public-input-only trace contracts for cryptographic primitives (`SHAKE256`, `BLAKE2b`,
`ChaCha20-Poly1305`, `genMat`/`genSecret`, bit-packers) composed with the shallow `CTComp`
algorithmic model for Stage-1 U-12 decapsulation. -/
abbrev Stage1LeafCTContracts := @Xiphos.Leakage.Stage1LeafCTContracts

/-! ## 4. Canonical ROM & QROM Game 0 -/

/-- **Canonical Single-`matSeed` Classical-ROM Game 0 Distribution** (CF-05):
starts from the empty oracle log `[]`, samples `s, ms, z` honestly, derives all `M` diversified
public keys from a single `matSeed`, and executes the adaptive adversary against real
`decapU12Game0Comp` with all 7 random oracles live. -/
noncomputable abbrev unifiedGame0Dist := @Xiphos.Security.unifiedGame0Dist

/-- Real classical-ROM Game 0 Berik U-12 decapsulation oracle computation (with `z` and `H_fb`
live for implicit-rejection fallback). -/
abbrev decapU12Game0Comp := @Xiphos.Security.decapU12Game0Comp

/-- **Canonical Honest Live Interactive QROM Game 0 Acceptance Probability**:
averages over `honestSampleAvg` (secrets, `H_ss`, `H_div`, `z`, `ms`, `fbBits`, `H_ct`, `H_pk`,
`H_FO`) and runs the 7-oracle interactive quantum adversary against `honestRealDecapOracle`. -/
noncomputable abbrev probHonestGame0 := @Xiphos.QROM.probHonestGame0

/-- Canonical keys-first `(j, msg)` candidate extractor over the compressed `H_FO` database,
shared between `CandidateExtraction.firstCandidate` and `FailingGracefully.findDbCandidate?`
(CF-01, CF-07). -/
abbrev firstCandidate := @Xiphos.QROM.firstCandidate

/-- Live QROM Game 2–3 simulator oracle performing consistent `programHFO` and internal classical
`H_ss`/`H_KDF` routing for non-challenge ciphertexts (CF-02). -/
abbrev liveSimOracleFull := @Xiphos.QROM.liveSimOracleFull

/-- Secret-free reduction adapter constructing a `CanonicalMFfpNgGame` adversary from a QROM
decapsulation-failure witness (CF-07, H-02). -/
abbrev mkSecretFreeMFfpNgAdv := @Xiphos.QROM.mkSecretFreeMFfpNgAdv

/-- **Coupled Stage-1 Game Leakage Function**: defined directly as `(stage1U12CT ...).2`
evaluated on the live game secrets, primitives, and oracle table (zero uncoupled `actualLeak`
callbacks). -/
abbrev stage1GameLeak := @Xiphos.Leakage.stage1GameLeak

/-- Leakage-augmented single-`matSeed` Classical-ROM Game 0 distribution, emitting
`stage1GameLeak` alongside every decapsulation oracle response. -/
noncomputable abbrev unifiedGame0LeakDist := @Xiphos.Leakage.unifiedGame0LeakDist

/-- Leakage-augmented Honest Live Interactive QROM Game 0 acceptance probability, emitting
`stage1GameLeak` alongside every decapsulation oracle response. -/
noncomputable abbrev probHonestGame0Leak := @Xiphos.Leakage.probHonestGame0Leak

/-! ## 5. Headline Security Theorems (Pinned in `Xiphos/TrustBoundary.lean`) -/

/-- **Headline Abstract Classical-ROM IND-CCA2 + Berik U-12 Theorem.**
Chains real single-`matSeed` `unifiedGame0Dist` through Games `1 → 2 → 3 → 4` with key-averaged
HHK17 `pkeMaxKeyDfr`, explicit `game01FullErr`, seeded MLWR, `genSecret` XOF advantage, and
selective challenge scope. Classical ROM only. -/
abbrev xiphos_unified_rom_ind_cca2_u12_prob_le :=
  @Xiphos.Security.xiphos_unified_rom_ind_cca2_u12_prob_le

/-- **Concrete Xiphos-768 Unified Classical-ROM IND-CCA2 + U-12 Capstone (`M = 10⁶`).**
Pins Kopis-768 types, `kopis768MKeyPkeScheme`, `kopisEncodePk`/`kopisEncodeCt`, key-averaged
DFR `2⁻¹³⁶`, and statistical + DFR bounds `≤ 2⁻⁸²` (`qH = 2⁴⁸`) and `≤ 2⁻⁶⁶` (`qH = 2⁶⁴`).
Selective challenge scope; classical ROM only. -/
abbrev xiphos768_unified_rom_capstone :=
  @Xiphos.Capstones.xiphos768_unified_rom_capstone

/-- **Concrete Xiphos-1024 Unified Classical-ROM IND-CCA2 + U-12 Capstone (`M = 10⁶`).**
Pins Kopis-1024 types, `kopis1024MKeyPkeScheme`, `kopisEncodePk`/`kopisEncodeCt`, key-averaged
DFR `2⁻¹⁶⁵`, and statistical + DFR bounds `≤ 2⁻¹¹¹` (`qH = 2⁴⁸`) and `≤ 2⁻⁹⁵` (`qH = 2⁶⁴`).
Selective challenge scope; classical ROM only. -/
abbrev xiphos1024_unified_rom_capstone :=
  @Xiphos.Capstones.xiphos1024_unified_rom_capstone

/-- **Concrete Xiphos-768 Adaptive Classical-ROM Unlinkability Capstone (`M = 10⁶`).**
Reduces adaptive unlinkability to two `(10⁶ + 1)`-block matrix-uniform MLWR advantages, explicit
`genMatDistAdvantage` terms, and `(2 q_div + 1) / 2²⁵⁶` decoupling error. Classical ROM only. -/
abbrev xiphos768_unlinkability_capstone :=
  @Xiphos.Capstones.xiphos768_unlinkability_capstone

/-- **Concrete Xiphos-1024 Adaptive Classical-ROM Unlinkability Capstone (`M = 10⁶`).**
Reduces adaptive unlinkability to two `(10⁶ + 1)`-block matrix-uniform MLWR advantages, explicit
`genMatDistAdvantage` terms, and `(2 q_div + 1) / 2²⁵⁶` decoupling error. Classical ROM only. -/
abbrev xiphos1024_unlinkability_capstone :=
  @Xiphos.Capstones.xiphos1024_unlinkability_capstone

/-- **Headline Honest Live Interactive QROM IND-CCA2 + Berik U-12 Theorem.**
Chains `probHonestGame0` through Games `1 → 2 → 2.25 → 2.5 → 2.75 → 3 → 3Gen → 3Mlwr → 4` with
zero fixed-view collapse (defeating C-1), consistent `matchCap`/simulator `H_KDF` accounting
(defeating C-2), Option 2 `genMat`/`genSecret` decoupling, and `(qD + 1) * δInd` overhead. -/
abbrev honest_live_qrom_ind_cca2_u12_prob_le :=
  @Xiphos.QROM.honest_live_qrom_ind_cca2_u12_prob_le

/-- **Xiphos-768 Live QROM IND-CCA2 + U-12 Capstone (`M = 10⁶`, `m = 256`).** -/
abbrev xiphos768_live_qrom_ind_cca2_u12_capstone :=
  @Xiphos.QROM.Capstones.xiphos768_live_qrom_ind_cca2_u12_capstone

/-- **Xiphos-1024 Live QROM IND-CCA2 + U-12 Capstone (`M = 10⁶`, `m = 256`).** -/
abbrev xiphos1024_live_qrom_ind_cca2_u12_capstone :=
  @Xiphos.QROM.Capstones.xiphos1024_live_qrom_ind_cca2_u12_capstone

/-- **Xiphos-768 Live QROM Finite-Security Evaluations** at `(2⁴⁸, 2³²)` and `(2⁶⁴, 2⁴⁰)` for
honest birthday-safe spreadness `γ ∈ {224, 240, 254, 255}` and `δInd = 2⁻¹³⁶`. -/
abbrev xiphos768_qrom_finite_security :=
  @Xiphos.QROM.Capstones.xiphos768_qrom_finite_security

/-- **Xiphos-1024 Live QROM Finite-Security Evaluations** at `(2⁴⁸, 2³²)` and `(2⁶⁴, 2⁴⁰)` for
honest birthday-safe spreadness `γ ∈ {224, 240, 254, 255}` and `δInd = 2⁻¹⁶⁵`. -/
abbrev xiphos1024_qrom_finite_security :=
  @Xiphos.QROM.Capstones.xiphos1024_qrom_finite_security

/-- **Headline Comparative Capstone**: live HHM22 + DFMS22 QROM bound escapes the naive HHK17
`8 q_FO² δ` cliff for Xiphos-768 at `(qH = 2⁶⁴, qD = 2⁴⁰)` with honest `γ ∈ {224, 240, 254, 255}`. -/
abbrev xiphos768_hhm22_escapes_hhk17_cliff_capstone :=
  @Xiphos.QROM.Capstones.xiphos768_hhm22_escapes_hhk17_cliff_capstone

/-- **Joint-`H_div` Interactive QROM Unlinkability Theorem** (CF-06): samples `rho0, rho1`
jointly, charges explicit `ms0 = ms1` diagonal `1 / |Seed|`, and decouples `genMat` via
`unlinkGenMatAdv`. -/
abbrev xiphos_interactive_qrom_unlinkability_prob_le :=
  @Xiphos.QROM.xiphos_interactive_qrom_unlinkability_prob_le

/-- **Classical-ROM Constant-Time Leakage Transfer Theorem**: any adversary observing the live
`(stage1U12CT ...).2` Stage-1 trace gets zero extra advantage over
`xiphos_unified_rom_ind_cca2_u12_prob_le` (no uncoupled `actualLeak`/`hct` callback). -/
abbrev leakage_augmented_rom_ind_cca2_prob_le :=
  @Xiphos.Leakage.leakage_augmented_rom_ind_cca2_prob_le

/-- **Interactive-QROM Constant-Time Leakage Transfer Theorem**: any quantum adversary observing
the live `(stage1U12CT ...).2` Stage-1 trace gets zero extra advantage over
`honest_live_qrom_ind_cca2_u12_prob_le` (no uncoupled `actualLeak`/`hct` callback). -/
abbrev leakage_augmented_qrom_ind_cca2_prob_le :=
  @Xiphos.Leakage.leakage_augmented_qrom_ind_cca2_prob_le

/-- **Canonical Multi-Key HHM22 No-Cliff Theorem**: at `qD = 2⁶⁴`, the swapped-expectation
`(qD + 1) * δInd` overhead stays `< 2⁻⁷¹ < 2⁻⁶⁰` (Kopis-768) and `< 2⁻¹⁰⁰ < 2⁻⁶⁰` (Kopis-1024),
avoiding the naive `8 q_FO² G(t)` cliff. -/
abbrev canonical_mFfpNg_kopis_no_cliff :=
  @Xiphos.QROM.canonical_mFfpNg_kopis_no_cliff

end Xiphos.TrustedDefs
