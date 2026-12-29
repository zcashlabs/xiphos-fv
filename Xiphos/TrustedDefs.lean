module

public import Xiphos.Params
public import Xiphos.Batch
public import Xiphos.U12
public import Xiphos.Kopis.Spread
public import Xiphos.Kopis.Bridge
public import Xiphos.Kopis.DFR
public import Xiphos.Kopis.DFRBridge
public import Xiphos.Kopis.SpreadBridge
public import Xiphos.Security.Model
public import Xiphos.Security.Game12
public import Xiphos.Security.MLWR
public import Xiphos.Security.Unlinkability
public import Xiphos.Security.UnifiedROM
public import Xiphos.Capstones
public import Xiphos.QROM.FailingGracefully
public import Xiphos.QROM.InteractiveQROM
public import Xiphos.QROM.CandidateExtraction
public import Xiphos.QROM.HonestExperiment
public import Xiphos.QROM.LiveCapstone
public import Xiphos.QROM.Capstones
public import Xiphos.QROM.Resampling
public import Xiphos.QROM.PolyOracle
public import Xiphos.QROM.ImplicitHq
public import Xiphos.QROM.ImplicitHqTight
public import Xiphos.QROM.KopisTight
public import Xiphos.QROM.ImplicitHqPoly
public import Xiphos.QROM.SparseDFO
public import Xiphos.QROM.ImplicitHqActiveTest
public import Xiphos.QROM.ResidualReductions
public import Xiphos.Kopis.CollWeight
public import Xiphos.Leakage.SideChannelBridge

@[expose] public section

/-!
# Xiphos Trusted Definitions & Single-File Audit Entrypoint

Single-file, zero-proof TCB audit entrypoint for the Xiphos formalization (updated for Wave 12).
Re-exports (via transparent `abbrev` aliases) the primary definitions, bridges, cryptographic
assumptions, residual hypotheses, negative counterexamples, canonical Game 0 experiments, headline
classical-ROM theorems, and conditional QROM sub-reduction statements for external review
(additional unaliased carriers are indexed in item 3 below).

Contains **no `sorry`, no bespoke `axiom`, no `native_decide`, and no proof bodies**.
See `docs/wave12-status.md` (extending `docs/wave11-status.md` and `docs/wave10-status.md`) for
the authoritative per-finding status and residual-assumptions ledger.

## Reading Guide

1. **Protocol & `Spec ↔ Model` Bridge** — core types, primitive record, Berik U-12 deferred-order
   decapsulation, Game 0 linking lemmas, and checked batch decapsulation with `CompletionId`.
2. **Concrete Seeded Kopis-768 / Kopis-1024** — deployed parameter sets, multi-key PKE schemes,
   and byte codecs (`992`/`1088` bytes for 768; `1312`/`1472` bytes for 1024).
3. **Named Cryptographic Assumptions & Residual Hypotheses** — every undischarged assumption and
   hypothesis surfaced by the headline theorems: `MLWR` / `seededMlwrAdvantage`, AEAD
   IND-CPA/INT-CTXT, XOF pseudorandomness (`genMat`/`genSecret`), `AdmissibleKeySeededSpreadAssumptionA4`
   (alongside the disproved algebraic `FixedKeySeededSpreadAssumptionA4`), Kopis DFR one-sided
   marginal tail domination (`KopisDfrIndependenceAssumption` / `KopisCoeffTailBound`, yielding
   single-key `2⁻¹³¹` / `2⁻¹⁵⁹` in `DFR.lean`, Fourier/Bahadur–Rao single-key `2⁻¹³⁶` / `2⁻¹⁶⁵`
   and `M = 10⁶` union `2⁻¹¹⁶` / `2⁻¹⁴⁵` in `DFRBridge.lean` given explicit `hfail`), key-averaged
   `pkeMaxKeyDfr`, HHM22 `CanonicalMFfpNgGame`, `canonicalMFfpNgGameOfCfg`, `LiveHop12Witness`,
   `HonestMlwrBridge`, `liveOwStepBound`, `honestCtCollProb`, `simCandSsSet`, and external
   `Stage1LeafCTContracts`.
   Unaliased definitions indexed here for auditors (no extra `abbrev` added in this prose-only
   pass): `UnifiedCcaAdversary`, `AdaptiveSeededUnlinkabilityAdversary`, `InteractiveXiphosQAdv`,
   `InteractiveSeededUnlinkQAdv`, `InteractiveSeededUnlinkEnv`, `probQromGuessNoColl`,
   `probQromGuessRaw`, `unlinkRomSeededTrueGuessGame`, `KopisCoeffTailBound`, and
   `ReducedLiveHop12Witness`.
4. **Experiment Configurations & Canonical ROM / QROM Game 0** — `UnifiedConfig`,
   `HonestQromConfig`, `HonestCtxNoSsKdf`, `unifiedGame0Dist`, `decapU12Game0Comp`,
   `probHonestGame0`, `firstCandidate`, `liveSimOracleFull`, `mkSecretFreeMFfpNgAdv`, and coupled
   Stage-1 leakage experiments.
5. **Headline Theorems (Classical ROM Selective Hybrid Confidentiality + Experimental U-12 &
   Wire-PK Unlinkability)** — transparent aliases for the headline classical-ROM theorems and
   wire-PK `(ρ, b)` unlinkability capstones (no adaptive challenge selection, no standalone
   real-or-random KEM experiment, and no ciphertext anonymity endpoint).
6. **Conditional QROM Sub-Reductions, Arithmetic Checks & Leakage Transfer** — modular live QROM
   theorems (explicitly conditional on `LiveHop12Witness`, `hMatchCap`, and unreduced
   `εTable13`/`εTable32`), pure external-parameter arithmetic checks, legacy matrix-only
   unlinkability, and leakage-transfer theorems conditional on `Stage1LeafCTContracts`.
7. **Mechanized Counterexamples & Separation Witnesses (Waves 9–10)** — disproofs of legacy A4,
   `9366914` KDF/collision contradictions, Fable C2 table-programming gap, colliding `matchCap = 1`,
   matrix-only seed hiding, and shallow `CTComp` / empty-contract limits.

## Explicit Scope Boundaries

- **Final headline scope**: **Classical ROM selective hybrid confidentiality with adaptive
  post-challenge queries + experimental Berik U-12** (`xiphos_unified_rom_*`,
  `xiphos{768,1024}_unified_rom_capstone*`) and **wire-PK `(ρ, b)` unlinkability**
  (`adaptive_seeded_unlinkability_prob_le`, `xiphos_interactive_qrom_seeded_unlinkability_prob_le`,
  `xiphos{768,1024}_qrom_unlinkability_capstone`) are the headline results. The **live QROM
  selective hybrid confidentiality + experimental U-12 stack** is explicitly a set of
  **conditional, modular sub-reductions**.
- **Selective challenge scope (no adaptive Phase 1, no standalone KEM, no ciphertext anonymity)**:
  In both classical-ROM and QROM games, `(pt0, pt1, challengeIdx, epkStar)` are fixed in
  `UnifiedConfig` / `HonestQromConfig` before sampling and before any oracle query. Adaptive
  challenge selection, a standalone real-or-random KEM experiment, and two-recipient ciphertext
  anonymity are **not formalized** (anonymity is an open endpoint; Game 2 → 4 compares plaintext
  bits at one recipient).
- **Quantum unlinkability & fixed QROM oracle schedule**:
  `xiphos_interactive_qrom_seeded_unlinkability_prob_le` and
  `xiphos{768,1024}_qrom_unlinkability_capstone` score equal master seeds (`ms0 = ms1`) as `0`
  (`probQromGuessNoColl`), while `probQromGuessRaw` gives wallet `0` priority in the shared table
  on equality and fixes non-`H_div` tables and unprogrammed `H_div` rows to `baseTables` (no full
  shared-table collision game). In `InteractiveXiphosQAdv`, the oracle schedule `sched` (oracle
  names, order, and query counts between classical decapsulations) is fixed before the public view;
  `initStateOf`, unitaries, `queryExtractOf`, and `outProjOf` may adapt to the view/transcript.
- **Projected decapsulation queries & experimental U-12**:
  `DecapQuery` is the projected triple `(epk, aeadCt, ctX)` with total `kaAgree`; nullifier and
  commitment are captured only by the fixed `checkNote` callback rather than independent per-query
  adversary inputs. Wire-output parsing, malformed inputs failing before Stage 1, and full wire
  replay rules are unresolved. The `Spec ↔ Model` / Game 0 result-equality bridges
  (`decapU12With_ofPrimitives_*`, `decapU12Game0Comp_*`) prove **result equality only** under
  matching functions and tables (fixed-table output is independent of fallback secret `z`; failure
  returns before comparing reconstructed ciphertext), not dummy execution or constant time. The U-12
  deferred check order is **experimental**, not
  draft-compliant (`note_encryption.rs` in the drafted path branches on tag and note failures).
- **Conditional QROM Hop 1 → 2 (`LiveHop12Witness`)**: `honest_live_qrom_ind_cca2_u12_prob_le`
  eliminates `hOwStep` internally (`live_game225_to_game25_ow_le`), drops the unused decorative
  `hMsgComplete` hypothesis (Wave 10; holds for any fixed `msgEnum`), pins `ffpGame` definitionally
  to `canonicalMFfpNgGameOfCfg cfg`, pins `kdfG`/`kdfH` to `programHKdf`/`ctx.hKdf`, and separates
  the Fable C2 `honestGame1Tables` ↔ `honestGame3Tables` mismatch into explicit unreduced terms
  `εTable13` / `εTable32` (outside `liveQromStatOverhead`). It remains **conditional** on
  `W12 : ∀ b, LiveHop12Witness ...` (remaining C3 fields witness-chosen; `εTable13`/`εTable32`
  unreduced; see `docs/wave10-status.md`).
- **Shallow CT trace model**: `CTComp` / `IsCT` tracks *only* explicitly emitted `LeakEvent`s
  (`isCT_pure_accepts_secret_branch`); `Stage1LeafCTContracts` are external per-leaf assumptions
  (`vacuous_empty_contracts_leak_nil`). Rust/LLVM CT preservation is audited externally.
- **Non-discharged seeded spreadness & DFR**: `FixedKeySeededSpreadAssumptionA4` is **disproved**
  for every `γ > 0` at unconstrained algebraic `pk = ⟨0, 0⟩`
  (`not_fixedKeySeededSpreadAssumptionA4_of_pos`). Algebraic `AdmissibleKeySeededSpreadAssumptionA4`
  without restricting `matA ∈ Set.range genMat` is also false at `γ = 255`; Wave 12 restricts to
  `admissibleSeededKopisPk` and generated admissible matrices (`γ = 242, εSam ≤ 2⁻²⁴³`,
  conditional on non-PPT `genMatDistAdvantage` and `(rho, c)`-indexed `samplerDistAdvantage`).
  `Kopis.DFR` proves single-key `2⁻¹³¹` / `2⁻¹⁵⁹`; `DFRBridge` upgrades single-key bounds to
  `2⁻¹³⁶` / `2⁻¹⁶⁵` (Fourier/Bahadur–Rao) and `M = 10⁶` union `pkeMaxKeyDfr` /
  `PublishedKeyDfrBound` to `2⁻¹¹⁶` / `2⁻¹⁴⁵` (conditional on `hfail` and one-sided marginal tail
  domination `KopisCoeffTailBound` / `KopisDfrIndependenceAssumption`, zero additive XOF slack).
- **Independent key sampling vs. deployed `H_kg`**: Classical/QROM games sample `(s, matSeed, z)`
  independently rather than running deployed `H_kg` expansion (`kopis_idealHkg_to_modelKeyDist_le`).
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

/-- Experimental U-12 deferred-order two-stage decapsulation (`botStage1 | botStage2 | note`,
not draft-compliant). Stage 1 runs KDF, AEAD decryption, diversifier extraction, and Xiphos FO
re-encryption (`FoValid`); Stage 2 runs `checkNote` only after Stage 1 accepts. -/
abbrev DeferredOrderDecap := @Xiphos.U12.DeferredOrderDecap

/-- Model-level Berik U-12 decapsulation function parameterized by `XiphosAlg`, secret key `s`,
diversified matrix-seed map `rhoOf : T.Div → T.Seed` (no `ms` or fallback `z` parameter),
classical viewing key `ivkC`, fixed oracle tables `O`, and query `q`. -/
abbrev decapU12With := @Xiphos.Security.decapU12With

/-- **Exact `Spec ↔ Model` Result-Equality Bridge**: `decapU12With` instantiated with
`XiphosAlg.ofPrimitives` returns the same outcome as `DeferredOrderDecap` under matching functions
and oracle tables. Result equality only (fixed-table output is independent of fallback secret `z`;
failure returns before comparing reconstructed ciphertext) — does **not** certify dummy execution,
constant time, or compliance with the drafted non-deferred closure order. -/
abbrev decapU12With_ofPrimitives_eq_deferredOrderDecap :=
  @Xiphos.Security.decapU12With_ofPrimitives_eq_deferredOrderDecap

/-- **Game 0 Result-Equality Linking Lemma (CF-04)**: on fixed tables `O`, `decapU12Game0Comp`
returns the same outcome as `decapU12With` (`rhoOf d := O .H_div (matSeed, d)`). Result equality
only (independent of `z`; not dummy-execution or constant-time evidence). -/
abbrev decapU12Game0Comp_runTables_eq_decapU12With :=
  @Xiphos.Security.decapU12Game0Comp_runTables_eq_decapU12With

/-- **End-to-End `Spec ↔ Game 0` Result-Equality Bridge (CF-04)**: under matching functions and
fixed tables `O`, `decapU12Game0Comp` over `XiphosAlg.ofPrimitives` returns the same outcome as
`DeferredOrderDecap` (result equality only; not CT or draft-closure evidence). -/
abbrev decapU12Game0Comp_ofPrimitives_runTables_eq_deferredOrderDecap :=
  @Xiphos.Security.decapU12Game0Comp_ofPrimitives_runTables_eq_deferredOrderDecap

/-- Batch Phase 2 decapsulation tagged with `CompletionId` to prevent cross-trial and
cross-invocation mispairing (Finding M-03). Callers are obligated to supply fresh `InvId`s. -/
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

/-! ## 3. Named Cryptographic Assumptions & Residual Hypotheses -/

/-- **XOF Sampler Pseudorandomness Advantage**: distinguishing advantage between a seeded
deterministic sampler (e.g., `genSecret : T.FoRand → EncSecret`) and its idealized distribution
(`encSecretDist`). Carried explicitly in ROM and QROM bounds (CF-04). -/
noncomputable abbrev samplerDistAdvantage := @Xiphos.Security.samplerDistAdvantage

/-- **Matrix-Expansion XOF Advantage**: distinguishing advantage between `M` matrices expanded
via `genMat : T.Seed → Matrix` from uniform seeds and `M` independent uniform matrices.
Carried explicitly in matrix-only ROM/QROM unlinkability and MLWR hops (CF-04, CF-06). -/
noncomputable abbrev genMatDistAdvantage := @Xiphos.Security.genMatDistAdvantage

/-- **Decision-MLWR Distinguishing Advantage** over `M` matrix-vector blocks (matrix-only). -/
noncomputable abbrev mlwrAdvantage := @Xiphos.Security.mlwrAdvantage

/-- **Seed-Visible Decision-MLWR Distinguishing Advantage** (CF-04 / Astra HIGH-5): exposes the
matrix seed `ρ` alongside the sample block; strictly distinguished from matrix-only
`mlwrAdvantage` (`mlwrAdvantage_ofSeeded_le`). -/
noncomputable abbrev seededMlwrAdvantage := @Xiphos.Security.seededMlwrAdvantage

/-- **AEAD One-Time IND-CPA Distinguishing Advantage** (Game 4 residual). -/
noncomputable abbrev aeadIndCpaAdvantage := @Xiphos.Security.aeadIndCpaAdvantage

/-- **AEAD Integrity of Ciphertexts (INT-CTXT) Advantage** (used in challenge-guard hops). -/
noncomputable abbrev aeadIntCtxtAdvantage := @Xiphos.Security.aeadIntCtxtAdvantage

/-- **Legacy Assumption A4 (DISPROVED for all `γ > 0`)**: quantifies over *all* unconstrained
algebraic `PkePublicKey P`, including `pk = ⟨0, 0⟩` where encryption is constant in `r`
(`not_fixedKeySeededSpreadAssumptionA4_of_pos`). Retained only to state the counterexample; use
`AdmissibleKeySeededSpreadAssumptionA4` for the repaired predicate. -/
abbrev FixedKeySeededSpreadAssumptionA4 := @Xiphos.Kopis.FixedKeySeededSpreadAssumptionA4

/-- **Repaired Assumption A4 (admissible-key seeded `γ`-spreadness, CF-08)**:
restricts fixed-key seeded spreadness to `admissiblePk` (excluding `⟨0, 0⟩`; see
`not_admissible_zero_pk_of_admissibleKeySeededSpreadA4`). Without restricting `pk.matA` to
`Set.range genMat`, `γ = 255` is still false over all algebraic admissible matrices; see
`SpreadBridge.admissibleSeededKopisPk` and `kopis{768,1024}_admissibleSeededKeySpreadA4_242`. -/
abbrev AdmissibleKeySeededSpreadAssumptionA4 := @Xiphos.Kopis.AdmissibleKeySeededSpreadAssumptionA4

/-- Predicate stating that a seeded PKE encryption algorithm is `γ`-spread under uniform
256-bit `H_FO` randomness seeds (`max_{pk, m, ct} Pr_r[Enc(pk, m; r) = ct] ≤ 2⁻ᵞ`, `γ ≤ 256`). -/
abbrev IsSeededPkeGammaSpread := @Xiphos.Kopis.IsSeededPkeGammaSpread

/-- **Kopis DFR One-Sided Marginal Tail-Domination Assumption (`hmarg`)**:
states that each coefficient's real rounding-noise tail is bounded by the exact
`kopisCoeffSamplePMF` model tail (zero additive XOF slack; not literal joint independence).
In `Kopis.DFR` (Chernoff) this yields single-key `2⁻¹³¹` / `2⁻¹⁵⁹`; in `Kopis.DFRBridge`
(Fourier/Bahadur–Rao, plus explicit `hfail`) it yields single-key `2⁻¹³⁶` / `2⁻¹⁶⁵` and `M = 10⁶`
union `pkeMaxKeyDfr` / `PublishedKeyDfrBound` `2⁻¹¹⁶` / `2⁻¹⁴⁵` (see also weakened
`KopisCoeffTailBound` at `2⁻¹⁴⁴` / `2⁻¹⁷³`). -/
abbrev KopisDfrIndependenceAssumption := @Xiphos.Kopis.KopisDfrIndependenceAssumption

/-- **Per-Key Worst-Case-Over-Messages HHK17 DFR Quantity**:
`max_{(d, pk_j)} max_m Pr_{r}[Dec(s, pk_j, Enc(pk_j, m; r)) ≠ m]`.
In the unified ROM bounds, this is **key-averaged** over `(s, rho)` (H-03 / H-04). Given `hfail`
and per-key `KopisCoeffTailBound` at `2⁻¹⁴⁴` / `2⁻¹⁷³`, `DFRBridge` proves `2⁻¹¹⁶` / `2⁻¹⁴⁵` at
`M = 10⁶` (the `20`-bit `M`-union gap inside `𝔼` remains open). -/
noncomputable abbrev pkeMaxKeyDfr := @Xiphos.Security.pkeMaxKeyDfr

/-- **Canonical Multi-Key HHM22 Non-Generic Failure-Finding Game**:
samples two independent honest key families (`pubDist.prod keyDist`), exposes only `pubOf`,
and tests against the actual PKE decryption-failure predicate. Swapped expectation over
fixed-candidate `δInd` yields `(qD + 1) * δInd` with no `8 q_FO² G(t)` cliff (CF-07, H-02, M-05).
Note: the fixed-candidate premise (`∀ c, Pr_sec[Fail] ≤ δInd`) is distinct from classical
key-averaged `pkeMaxKeyDfr`. -/
abbrev CanonicalMFfpNgGame := @Xiphos.QROM.CanonicalMFfpNgGame

/-- **Canonical `M-FFP-NG` Game Pinned to `HonestQromConfig` (Wave 10)**:
fixes `alg := cfg.alg` and `keyDist := cfg.secretDist × uniform (Fin M → T.Seed)` with real PKE
`failCheck`, eliminating witness-chosen `ffpGame` from `LiveHop12Witness`. -/
noncomputable abbrev canonicalMFfpNgGameOfCfg := @Xiphos.QROM.canonicalMFfpNgGameOfCfg

/-- **Conditional QROM Hop 1 → 2 Witness Structure** (CF-01):
carries `pkHashNoColl` and real sampled `hKdf` via `HonestCtxNoSsKdf` (fixing the two `9366914`
contradictions), pins `ffpGame := canonicalMFfpNgGameOfCfg cfg` and `kdfG`/`kdfH` to
`programHKdf`/`ctx.hKdf`, and separates Fable C2's `honestGame1Tables` ↔ `honestGame3Tables`
mismatch into explicit unreduced `εTable13` / `εTable32` fields. Remains an **open conditional
hypothesis** in `honest_live_qrom_ind_cca2_u12_prob_le` (Carbon 3.1 / Fable C3 witness-chosen
fields remain untied to `A` / `cfg.alg`, and `εTable13` / `εTable32` are unreduced). -/
abbrev LiveHop12Witness := @Xiphos.QROM.LiveHop12Witness

/-- **QROM Option 2 MLWR Bridge Record** (CF-04): links `HonestQromConfig` to concrete seeded
`genMat`, `genSecret`, `encodePk`, and `encSecretDist`. -/
abbrev HonestMlwrBridge := @Xiphos.QROM.HonestMlwrBridge

/-- **Internal QROM Hop 2.25 → 2.5 O2H Bound Term** (CF-02): now discharged *internally* by
`live_game225_to_game25_ow_le` (no `hOwStep` hypothesis remains on the live capstone). -/
noncomputable abbrev liveOwStepBound := @Xiphos.QROM.liveOwStepBound

/-- **Live QROM Ciphertext-Collision Probability** (CF-02): sits inside `compBit` of the live
capstone bound (not absorbed into `liveQromStatOverhead`). -/
noncomputable abbrev honestCtCollProb := @Xiphos.QROM.honestCtCollProb

/-- **Candidate Shared-Secret Set for Simulator `H_KDF` Routing** (CF-02): multiplicity bounded
by the explicit `matchCap` / `hMatchCap` hypothesis (`matchCap = 1` cannot hold unconditionally
for arbitrary colliding PKEs; see `colliding_pke_simCandSsSet_ge_two`). -/
abbrev simCandSsSet := @Xiphos.QROM.simCandSsSet

/-- **External Per-Leaf Constant-Time Assumptions**:
public-input-only trace contracts for cryptographic primitives (`SHAKE256`, `BLAKE2b`,
`ChaCha20-Poly1305`, `genMat`/`genSecret`, bit-packers) composed with the shallow `CTComp`
algorithmic model for Stage-1 U-12 decapsulation. These are unproved external hardware/compiler
assumptions (empty contracts trivially emit `[]`; see `vacuous_empty_contracts_leak_nil`). -/
abbrev Stage1LeafCTContracts := @Xiphos.Leakage.Stage1LeafCTContracts

/-! ## 4. Experiment Configurations & Canonical ROM / QROM Game 0 -/

/-- **Classical-ROM Experiment Configuration**: bundles `XiphosTypes`, `XiphosAlg`, seeded MLWR
and PKE parameters, `M`, and the **selectively fixed** `(pt0, pt1, challengeIdx, epkStar)`. -/
abbrev UnifiedConfig := @Xiphos.Security.UnifiedConfig

/-- **Live QROM Experiment Configuration**: bundles `XiphosTypes`, `XiphosAlg`, `Equiv`-based
`HonestOracleCodec`, `M`, oracle bit-length `m`, and the **selectively fixed** challenge. -/
abbrev HonestQromConfig := @Xiphos.QROM.HonestQromConfig

/-- Honest QROM sample context omitting `(ssStarBits, hKdf)` so the real sampled `hKdf` table is
retained uniformly across `diff_epk` guard hops (CF-01 fix). -/
abbrev HonestCtxNoSsKdf := @Xiphos.QROM.HonestCtxNoSsKdf

/-- **Canonical Single-`matSeed` Classical-ROM Game 0 Distribution** (CF-05):
starts from the empty oracle log `[]`, samples `s, ms, z` independently (not via deployed `H_kg`),
derives all `M` diversified public keys from a single `matSeed`, and executes the adaptive
adversary against real `decapU12Game0Comp` with all 7 random oracles live. -/
noncomputable abbrev unifiedGame0Dist := @Xiphos.Security.unifiedGame0Dist

/-- Real classical-ROM Game 0 experimental U-12 decapsulation oracle computation (queries `H_fb`
with `z` on every path and uses the answer only on failure, so fixed-table outcome is independent
of `z` and never returns a fallback key). Linked for result equality only to `decapU12With` /
`DeferredOrderDecap`. -/
abbrev decapU12Game0Comp := @Xiphos.Security.decapU12Game0Comp

/-- **Canonical Honest Live Interactive QROM Game 0 Acceptance Probability**:
averages over `honestSampleAvg` (secrets, `H_ss`, `H_div`, `z`, `ms`, `fbBits`, `H_ct`, `H_pk`,
`H_FO`) and runs the 7-oracle interactive quantum adversary against `honestRealDecapOracle`. -/
noncomputable abbrev probHonestGame0 := @Xiphos.QROM.probHonestGame0

/-- Canonical keys-first `(j, msg)` candidate extractor over the compressed `H_FO` database,
shared between `CandidateExtraction.firstCandidate` and `FailingGracefully.findDbCandidate?`. -/
abbrev firstCandidate := @Xiphos.QROM.firstCandidate

/-- Live QROM Game 2–3 simulator oracle performing consistent `programHFO` and internal classical
`H_ss`/`H_KDF` routing for non-challenge ciphertexts. Unbounded total-table brute-force simulator
over `msgEnum × Fin M` (passing `msgEnum = []` rejects every simulated decapsulation; Wave 10
dropped the unused decorative `hMsgComplete` hypothesis from the live theorem). -/
abbrev liveSimOracleFull := @Xiphos.QROM.liveSimOracleFull

/-- Secret-free reduction adapter constructing a `CanonicalMFfpNgGame` adversary from a QROM
decapsulation-failure witness (CF-07, H-02). -/
abbrev mkSecretFreeMFfpNgAdv := @Xiphos.QROM.mkSecretFreeMFfpNgAdv

/-- **Coupled Stage-1 Game Leakage Function**: defined directly as `(stage1U12CT ...).2`
evaluated on the live game secrets, primitives, and oracle table, given external
`Stage1LeafCTContracts`. -/
abbrev stage1GameLeak := @Xiphos.Leakage.stage1GameLeak

/-- Leakage-augmented single-`matSeed` Classical-ROM Game 0 distribution, emitting
`stage1GameLeak` alongside every decapsulation oracle response. -/
noncomputable abbrev unifiedGame0LeakDist := @Xiphos.Leakage.unifiedGame0LeakDist

/-- Leakage-augmented Honest Live Interactive QROM Game 0 acceptance probability, emitting
`stage1GameLeak` alongside every decapsulation oracle response. -/
noncomputable abbrev probHonestGame0Leak := @Xiphos.Leakage.probHonestGame0Leak

/-! ## 5. Headline Theorems: Classical ROM Selective Hybrid Confidentiality & Unlinkability -/

/-- **Headline Abstract Classical-ROM Selective Hybrid Confidentiality + Experimental U-12.**
Chains real single-`matSeed` `unifiedGame0Dist` through Games `1 → 2 → 3 → 4` with key-averaged
HHK17 `pkeMaxKeyDfr`, explicit `game01FullErr`, seed-visible MLWR, `genSecret` XOF advantage,
adaptive post-challenge queries over projected `(epk, aeadCt, ctX)` triples, and selective
challenge scope (no adaptive Phase 1, standalone KEM, or ciphertext anonymity). ROM only. -/
abbrev xiphos_unified_rom_ind_cca2_u12_prob_le :=
  @Xiphos.Security.xiphos_unified_rom_ind_cca2_u12_prob_le

/-- **Xiphos-768 Classical-ROM Selective Hybrid Confidentiality (`M = 10⁶`, generic `dfrExp`).** -/
abbrev xiphos768_unified_rom_capstone_of_dfr :=
  @Xiphos.Capstones.xiphos768_unified_rom_capstone_of_dfr

/-- **Xiphos-1024 Classical-ROM Selective Hybrid Confidentiality (`M = 10⁶`, generic `dfrExp`).** -/
abbrev xiphos1024_unified_rom_capstone_of_dfr :=
  @Xiphos.Capstones.xiphos1024_unified_rom_capstone_of_dfr

/-- **Concrete Xiphos-768 Classical-ROM Selective Hybrid Confidentiality + U-12 (`M = 10⁶`).**
Assumes external key-averaged DFR `2⁻¹³⁶` (not proved by `Kopis.DFR`). The `2⁻⁸² / 2⁻⁶⁶`
conjuncts are config-independent ROM+DFR arithmetic checks excluding `γ`, AEAD, `genSecret`, and
MLWR. Selective challenge with adaptive post-challenge queries; classical ROM only. -/
abbrev xiphos768_unified_rom_capstone :=
  @Xiphos.Capstones.xiphos768_unified_rom_capstone

/-- **Concrete Xiphos-1024 Classical-ROM Selective Hybrid Confidentiality + U-12 (`M = 10⁶`).**
Assumes external key-averaged DFR `2⁻¹⁶⁵` (not proved by `Kopis.DFR`). The `2⁻¹¹¹ / 2⁻⁹⁵`
conjuncts are config-independent ROM+DFR arithmetic checks excluding `γ`, AEAD, `genSecret`, and
MLWR. Selective challenge with adaptive post-challenge queries; classical ROM only. -/
abbrev xiphos1024_unified_rom_capstone :=
  @Xiphos.Capstones.xiphos1024_unified_rom_capstone

/-- **Wire-PK `(ρ, b)` Adaptive Classical-ROM Unlinkability Theorem** (CF-10):
exposes raw seed `ρ` in the public key and reduces directly to two `(M+1)`-block seeded
Decision-MLWR advantages plus `(2 * q_div + 1) / |Seed|`. Classical ROM only. -/
abbrev adaptive_seeded_unlinkability_prob_le :=
  @Xiphos.Security.adaptive_seeded_unlinkability_prob_le

/-- **Wire-PK `(ρ, b)` Interactive QROM Unlinkability Theorem** (CF-06): exposes raw seed `ρ`
and reduces `probQromGuessNoColl` (**equal master seeds `ms0 = ms1` discarded / scored `0`**;
non-`H_div` tables and unprogrammed `H_div` rows fixed to `baseTables`; no full shared-table
collision game) to `1/2 + 1/|Seed| + 4·qDiv/√|Seed| + 2` seeded Decision-MLWR advantages. Fixed
oracle schedule `sched`. -/
abbrev xiphos_interactive_qrom_seeded_unlinkability_prob_le :=
  @Xiphos.QROM.xiphos_interactive_qrom_seeded_unlinkability_prob_le

/-- **Xiphos-768 Wire-PK `(ρ, b)` QROM Unlinkability (`M = 10⁶`, `|Seed| = 2²⁵⁶`).**
Equal master seeds discarded (`probQromGuessNoColl`), non-`H_div` tables and unprogrammed `H_div`
rows fixed to `baseTables`, fixed oracle schedule; no full shared-table game or `genMat` gap. -/
abbrev xiphos768_qrom_unlinkability_capstone :=
  @Xiphos.QROM.Capstones.xiphos768_qrom_unlinkability_capstone

/-- **Xiphos-1024 Wire-PK `(ρ, b)` QROM Unlinkability (`M = 10⁶`, `|Seed| = 2²⁵⁶`).**
Equal master seeds discarded (`probQromGuessNoColl`), non-`H_div` tables and unprogrammed `H_div`
rows fixed to `baseTables`, fixed oracle schedule; no full shared-table game or `genMat` gap. -/
abbrev xiphos1024_qrom_unlinkability_capstone :=
  @Xiphos.QROM.Capstones.xiphos1024_qrom_unlinkability_capstone

/-! ## 6. Conditional QROM Sub-Reductions, Arithmetic Checks & Leakage Transfer -/

/-- **Conditional QROM Hop 1 → 2 Sub-Reduction (renamed from `live_hop12_zero_residual_prob_le`).**
Pins `ffpGame := canonicalMFfpNgGameOfCfg cfg` and `kdfG`/`kdfH` to `programHKdf`/`ctx.hKdf`, and
surfaces explicit unreduced `εTable13` / `εTable32` gaps. Still **conditional** on remaining C3
witness-chosen fields in `LiveHop12Witness`. -/
abbrev live_hop12_conditional_prob_le :=
  @Xiphos.QROM.live_hop12_conditional_prob_le

/-- **Honest Live Interactive QROM Selective Hybrid Confidentiality + U-12 (NOT headline).**
Chains `probHonestGame0` through Games `1 → 2 → 2NoColl → 2.25 → 2.5 → 2.75 → 3 → 3Gen → 3Mlwr → 4`.
Selective challenge with fixed oracle schedule `sched` and projected `(epk, aeadCt, ctX)` queries;
requires positive query premise `0 < A.qRO .H_FO + A.qRO .H_ss` (not met by
`reducedLiveHop12_q0_witness_exists`). Discharges `hOwStep` internally
(`live_game225_to_game25_ow_le`) and drops unused `hMsgComplete` (empty `msgEnum` rejects every
simulated decapsulation). Remains **conditional** on `W12 : ∀ b, LiveHop12Witness ...` (unreduced
`εTable13`/`εTable32` and C3 fields still open), `matchCap`/`hMatchCap`, and `honestCtCollProb`
(in `compBit`). -/
abbrev honest_live_qrom_ind_cca2_u12_prob_le :=
  @Xiphos.QROM.honest_live_qrom_ind_cca2_u12_prob_le

/-- **Xiphos-768 Live QROM Selective Hybrid Confidentiality (`M = 10⁶`, `m = 256`, `δInd`).**
Same generic specialization (`live_qrom_ind_cca2_u12_256_le`) as 1024; NOT a headline capstone.
Selective challenge, fixed oracle schedule, requires `0 < qRO .H_FO + qRO .H_ss`; conditional on
`W12` (unreduced `εTable13`/`εTable32`, C3 fields), `hMatchCap`, and external `δInd`. -/
abbrev xiphos768_live_qrom_ind_cca2_u12_conditional_of_hop12 :=
  @Xiphos.QROM.Capstones.xiphos768_live_qrom_ind_cca2_u12_conditional_of_hop12

/-- **Xiphos-1024 Live QROM Selective Hybrid Confidentiality (`M = 10⁶`, `m = 256`, `δInd`).**
Same generic specialization (`live_qrom_ind_cca2_u12_256_le`) as 768; NOT a headline capstone.
Selective challenge, fixed oracle schedule, requires `0 < qRO .H_FO + qRO .H_ss`; conditional on
`W12` (unreduced `εTable13`/`εTable32`, C3 fields), `hMatchCap`, and external `δInd`. -/
abbrev xiphos1024_live_qrom_ind_cca2_u12_conditional_of_hop12 :=
  @Xiphos.QROM.Capstones.xiphos1024_live_qrom_ind_cca2_u12_conditional_of_hop12

/-- **Xiphos-768 QROM Statistical-Overhead Arithmetic Check** at `(2⁴⁸, 2³²)` and `(2⁶⁴, 2⁴⁰)`
for external assumed parameters `matchCap = 1`, `γ ∈ {224, 240, 254, 255}`, and `δInd = 2⁻¹³⁶`
(excluding `compBit`, `εTable13`, and `εTable32`). Renamed from `xiphos768_qrom_finite_security`. -/
abbrev xiphos768_qrom_stat_overhead_arith :=
  @Xiphos.QROM.Capstones.xiphos768_qrom_stat_overhead_arith

/-- **Xiphos-1024 QROM Statistical-Overhead Arithmetic Check** at `(2⁴⁸, 2³²)` and `(2⁶⁴, 2⁴⁰)`
for external assumed parameters `matchCap = 1`, `γ ∈ {224, 240, 254, 255}`, and `δInd = 2⁻¹⁶⁵`
(excluding `compBit`, `εTable13`, and `εTable32`). Renamed from `xiphos1024_qrom_finite_security`. -/
abbrev xiphos1024_qrom_stat_overhead_arith :=
  @Xiphos.QROM.Capstones.xiphos1024_qrom_stat_overhead_arith

/-- **Conditional Comparative Arithmetic Check**: evaluates `liveQromStatOverhead` vs. `8 q_FO² δ`
for external assumed parameters `matchCap = 1`, `γ ∈ {224, 240, 254, 255}`, and `δInd = 2⁻¹³⁶` at
`(qH = 2⁶⁴, qD = 2⁴⁰)` (excluding `compBit`, `εTable13`, and `εTable32`). Renamed from
`xiphos768_hhm22_escapes_hhk17_cliff_capstone`. -/
abbrev xiphos768_hhm22_vs_hhk17_conditional_arith :=
  @Xiphos.QROM.Capstones.xiphos768_hhm22_vs_hhk17_conditional_arith

/-- **Kopis-768 Random-Matrix CBD Helper (`γ ≤ 255`).** Does *not* discharge fixed-key `H_FO`-seed
spreadness (`AdmissibleKeySeededSpreadAssumptionA4`). Renamed from `kopis768_qrom_spread_bridge`. -/
abbrev kopis768_randmat_cbd_helper :=
  @Xiphos.QROM.Capstones.kopis768_randmat_cbd_helper

/-- **Kopis-1024 Random-Matrix CBD Helper (`γ ≤ 255`).** Does *not* discharge fixed-key `H_FO`-seed
spreadness (`AdmissibleKeySeededSpreadAssumptionA4`). Renamed from `kopis1024_qrom_spread_bridge`. -/
abbrev kopis1024_randmat_cbd_helper :=
  @Xiphos.QROM.Capstones.kopis1024_randmat_cbd_helper

/-- **Legacy Concrete Xiphos-768 Adaptive Classical-ROM Matrix-Only Unlinkability Capstone (`M = 10⁶`).**
Hides `ρ` behind `genMat ρ`; see `adaptive_seeded_unlinkability_prob_le` for the wire-PK `(ρ, b)`
variant. Classical ROM only. -/
abbrev xiphos768_unlinkability_capstone :=
  @Xiphos.Capstones.xiphos768_unlinkability_capstone

/-- **Legacy Concrete Xiphos-1024 Adaptive Classical-ROM Matrix-Only Unlinkability Capstone (`M = 10⁶`).**
Hides `ρ` behind `genMat ρ`; see `adaptive_seeded_unlinkability_prob_le` for the wire-PK `(ρ, b)`
variant. Classical ROM only. -/
abbrev xiphos1024_unlinkability_capstone :=
  @Xiphos.Capstones.xiphos1024_unlinkability_capstone

/-- **Legacy Matrix-Only Interactive QROM Unlinkability** (hides `ρ` behind `genMat ρ`, scores
`ms0 = ms1` as `0`, fixes non-`H_div` tables and unprogrammed `H_div` rows to `baseTables`, fixed
`sched`; see `xiphos_interactive_qrom_seeded_unlinkability_prob_le` for wire-PK `(ρ, b)`). -/
abbrev xiphos_interactive_qrom_unlinkability_prob_le :=
  @Xiphos.QROM.xiphos_interactive_qrom_unlinkability_prob_le

/-- **Classical-ROM Leakage Transfer (Selective Hybrid Confidentiality + Experimental U-12)**:
zero extra advantage over `xiphos_unified_rom_ind_cca2_u12_prob_le` given external
`Stage1LeafCTContracts` (shallow trace model only; not compiled-binary CT evidence). -/
abbrev leakage_augmented_rom_ind_cca2_prob_le :=
  @Xiphos.Leakage.leakage_augmented_rom_ind_cca2_prob_le

/-- **Interactive-QROM Leakage Transfer (Selective Hybrid Confidentiality + Experimental U-12)**:
zero extra advantage over `honest_live_qrom_ind_cca2_u12_prob_le` given positive query premise
`0 < qRO .H_FO + qRO .H_ss`, `W12`, unreduced `εTable13`/`εTable32`, `hMatchCap`, and external
`Stage1LeafCTContracts` (fixed `sched`, shallow trace model only). -/
abbrev leakage_augmented_qrom_ind_cca2_prob_le :=
  @Xiphos.Leakage.leakage_augmented_qrom_ind_cca2_prob_le

/-- **Arithmetic No-Cliff Check**: pure `norm_num` inequality showing `(qD + 1) * δInd` stays
`< 2⁻⁷¹ < 2⁻⁶⁰` (`δInd = 2⁻¹³⁶`) and `< 2⁻¹⁰⁰ < 2⁻⁶⁰` (`δInd = 2⁻¹⁶⁵`) at `qD = 2⁶⁴`. Assumes
those `δInd` values externally; does *not* prove them for Kopis in Lean. -/
abbrev canonical_mFfpNg_kopis_no_cliff :=
  @Xiphos.QROM.canonical_mFfpNg_kopis_no_cliff

/-! ## 7. Wave 9–10 Mechanized Counterexamples & Separation Witnesses -/

/-- Disproof of legacy `FixedKeySeededSpreadAssumptionA4` for every `γ > 0` (`pk = ⟨0, 0⟩`). -/
abbrev not_fixedKeySeededSpreadAssumptionA4_of_pos :=
  @Xiphos.Kopis.not_fixedKeySeededSpreadAssumptionA4_of_pos

/-- Disproof of `9366914` `LiveHop12Witness` random-vs-zero KDF mismatch. -/
abbrev legacy_liveHop12_kdf_mismatch_unsat :=
  @Xiphos.QROM.legacy_liveHop12_kdf_mismatch_unsat

/-- Disproof of `9366914` `LiveHop12Witness` dropped collision-free restriction (`M ≥ 2`). -/
abbrev legacy_liveHop12_coll_drop_unsat :=
  @Xiphos.QROM.legacy_liveHop12_coll_drop_unsat

/-- Disproof of `9366914`/`654844b` Fable C2 statistical-only bridge between programmed
`honestGame1Tables` and unprogrammed `honestGame3Tables` (`m ≥ 3`, `qD = 0`, distributional
hypotheses; satisfiability witnessed by `legacy_liveHop12_c2_gap_hyps_sat`). -/
abbrev legacy_liveHop12_c2_gap_unsat :=
  @Xiphos.QROM.legacy_liveHop12_c2_gap_unsat

/-- Anti-vacuity satisfiability witness for `legacy_liveHop12_c2_gap_unsat`: explicit `m ≥ 3`
config and `2`-query quantum adversary (`q_pk = 1, q_FO = 1, qD = 0`) accepting w.p. `1` on
`honestGame1Tables` and w.p. `2⁻ᵐ` on `honestGame3Tables`. -/
abbrev legacy_liveHop12_c2_gap_hyps_sat :=
  @Xiphos.QROM.legacy_liveHop12_c2_gap_hyps_sat

/-- Counterexample showing `matchCap = 1` cannot hold unconditionally for colliding PKEs. -/
abbrev colliding_pke_simCandSsSet_ge_two :=
  @Xiphos.QROM.colliding_pke_simCandSsSet_ge_two

/-- Separation witness showing constant `genMat` hides `ρ` from matrix-only unlinkability views. -/
abbrev const_genMat_hides_seed_from_matrix_view :=
  @Xiphos.Security.const_genMat_hides_seed_from_matrix_view

/-- Witness showing `IsCT` accepts an arbitrary secret branch inside `pure` (emits no event). -/
abbrev isCT_pure_accepts_secret_branch :=
  @Xiphos.Leakage.isCT_pure_accepts_secret_branch

/-- Witness showing empty `Stage1LeafCTContracts` trivially produces zero leakage events. -/
abbrev vacuous_empty_contracts_leak_nil :=
  @Xiphos.Leakage.vacuous_empty_contracts_leak_nil

/-! ## 8. Wave 11 Implicit-`H_q(ct)` QROM Redesign (Tier 2, Conditional) -/

/-- Seed-and-randomness-averaged encryption spreadness over `s ∈ cfg.secretDist.support`. -/
abbrev SeedAvgUnpubSpreadBound := @Xiphos.QROM.SeedAvgUnpubSpreadBound

/-- Admissible-key encryption spreadness over `s ∈ cfg.secretDist.support` and `admissiblePk`. -/
abbrev PublishedKeySpreadBound := @Xiphos.QROM.PublishedKeySpreadBound

/-- Bad-key probability `Pr[∃ j, ¬ admissiblePk pk_j]` under `honestSampleDist cfg`. -/
noncomputable abbrev badPublishedKeyProb := @Xiphos.QROM.badPublishedKeyProb

/-- Key-averaged worst-key PKE decryption failure rate bound under `honestSampleDist cfg`. -/
abbrev PublishedKeyDfrBound := @Xiphos.QROM.PublishedKeyDfrBound

/-- Secret-free implicit-`H_q(ct)` U-12 decryption simulator reading recorded `D_FO` entries. -/
noncomputable abbrev implicitHqRecordedOracle := @Xiphos.QROM.implicitHqRecordedOracle

/-- `k`-wise uniformity over finite subsets (`Finset`-indexed, non-vacuous when `|X| < k`). -/
abbrev KWiseUniform := @Xiphos.QROM.KWiseUniform

/-- Key-and-message-averaged coin-collision weight. -/
noncomputable abbrev collWeight := @Xiphos.Kopis.collWeight

/-- Key-and-message-averaged pairwise coin-collision weight. -/
noncomputable abbrev pairCollWeight := @Xiphos.Kopis.pairCollWeight

/-- Conditional implicit-`H_q(ct)` multi-key selective hybrid confidentiality + experimental U-12
(`√(2 · εDfr)` variant; fixed oracle schedule, projected queries). -/
abbrev honest_implicit_hq_ind_cca2_u12_prob_le :=
  @Xiphos.QROM.honest_implicit_hq_ind_cca2_u12_prob_le

/-- Conditional implicit-`H_q(ct)` multi-key selective hybrid confidentiality + experimental U-12
(linear-in-`δ` `goodCoins` variant; fixed oracle schedule, projected queries). -/
abbrev honest_implicit_hq_goodCoins_ind_cca2_u12_prob_le :=
  @Xiphos.QROM.honest_implicit_hq_goodCoins_ind_cca2_u12_prob_le

/-- Explicit `bitVecPolyOraclePMF` Game 3 replacement for the 6 non-`H_pk`, non-`H_FO` tables. -/
abbrev probImplG3_bitVecPolyOracle_eq := @Xiphos.QROM.probImplG3_bitVecPolyOracle_eq

/-- Conditional leakage transfer over `honest_implicit_hq_ind_cca2_u12_prob_le` (selective hybrid
confidentiality + experimental U-12; fixed `sched`, external `Stage1LeafCTContracts`). -/
abbrev leakage_augmented_implicit_hq_ind_cca2_u12_prob_le :=
  @Xiphos.Leakage.leakage_augmented_implicit_hq_ind_cca2_u12_prob_le

/-- Conditional leakage transfer (linear-in-`δ` `goodCoins`, selective hybrid confidentiality +
experimental U-12; fixed `sched`, external `Stage1LeafCTContracts`). -/
abbrev leakage_augmented_implicit_hq_goodCoins_ind_cca2_u12_prob_le :=
  @Xiphos.Leakage.leakage_augmented_implicit_hq_goodCoins_ind_cca2_u12_prob_le

/-! ## 9. Wave 12 Gap-Closing Bridges, Tightened Bounds & All-7-Oracle `*Poly` (Tier 2, incl. `assert_computable +choice` pins) -/

/-- Tightened single-key Kopis-768 PKE DFR (`≤ 2⁻¹³⁶`, conditional on
`KopisDfrIndependenceAssumption` via Fourier/Bahadur–Rao). -/
abbrev kopis768_pke_decrypt_fail_prob_le_of_independence_tight :=
  @Xiphos.Kopis.kopis768_pke_decrypt_fail_prob_le_of_independence_tight

/-- Tightened single-key Kopis-1024 PKE DFR (`≤ 2⁻¹⁶⁵`, conditional on
`KopisDfrIndependenceAssumption` via Fourier/Bahadur–Rao). -/
abbrev kopis1024_pke_decrypt_fail_prob_le_of_independence_tight :=
  @Xiphos.Kopis.kopis1024_pke_decrypt_fail_prob_le_of_independence_tight

/-- Weakened single-key Kopis-768 PKE DFR (`≤ 2⁻¹³⁶`, from `KopisCoeffTailBound` at `2⁻¹⁴⁴`). -/
abbrev kopis768_pke_decrypt_fail_prob_le_of_tail_le :=
  @Xiphos.Kopis.kopis768_pke_decrypt_fail_prob_le_of_tail_le

/-- Weakened single-key Kopis-1024 PKE DFR (`≤ 2⁻¹⁶⁵`, from `KopisCoeffTailBound` at `2⁻¹⁷³`). -/
abbrev kopis1024_pke_decrypt_fail_prob_le_of_tail_le :=
  @Xiphos.Kopis.kopis1024_pke_decrypt_fail_prob_le_of_tail_le

/-- Kopis-768 key-averaged `PublishedKeyDfrBound` (`≤ 2⁻¹¹⁶` at `M = 10⁶`, conditional on `hfail`
and per-key `KopisDfrIndependenceAssumption` at `m = 0`). -/
abbrev kopis768_publishedKeyDfrBound_of_independence :=
  @Xiphos.Kopis.kopis768_publishedKeyDfrBound_of_independence

/-- Kopis-1024 key-averaged `PublishedKeyDfrBound` (`≤ 2⁻¹⁴⁵` at `M = 10⁶`, conditional on `hfail`
and per-key `KopisDfrIndependenceAssumption` at `m = 0`). -/
abbrev kopis1024_publishedKeyDfrBound_of_independence :=
  @Xiphos.Kopis.kopis1024_publishedKeyDfrBound_of_independence

/-- Kopis-768 concrete `UnifiedROM.hDFR` bridge (`≤ 2⁻¹¹⁶` at `M = 10⁶`, conditional on `hfail`
and per-key `KopisCoeffTailBound` at `2⁻¹⁴⁴`). -/
abbrev kopis768_unifiedRom_hDFR_of_tail_le := @Xiphos.Kopis.kopis768_unifiedRom_hDFR_of_tail_le

/-- Kopis-1024 concrete `UnifiedROM.hDFR` bridge (`≤ 2⁻¹⁴⁵` at `M = 10⁶`, conditional on `hfail`
and per-key `KopisCoeffTailBound` at `2⁻¹⁷³`). -/
abbrev kopis1024_unifiedRom_hDFR_of_tail_le := @Xiphos.Kopis.kopis1024_unifiedRom_hDFR_of_tail_le

/-- Abstract disjoint-indicator sharpness toy showing `𝔼[⨆_j X_j] = M · δ` cannot be improved from
per-key marginals `𝔼[X_j] = δ` alone (not a Kopis shared-secret witness). -/
abbrev max_key_expect_sharp_counterexample := @Xiphos.Kopis.max_key_expect_sharp_counterexample

/-- Kopis-768 seeded-range admissible A4 (`γ = 242`, `admissibleSeededKopisPk`, conditional on
`hSam` restricted to generated admissible matrices with `εSam ≤ 2⁻²⁴³`). -/
abbrev kopis768_admissibleSeededKeySpreadA4_242 :=
  @Xiphos.Kopis.SpreadBridge.kopis768_admissibleSeededKeySpreadA4_242

/-- Kopis-1024 seeded-range admissible A4 (`γ = 242`, `admissibleSeededKopisPk`, conditional on
`hSam` restricted to generated admissible matrices with `εSam ≤ 2⁻²⁴³`). -/
abbrev kopis1024_admissibleSeededKeySpreadA4_242 :=
  @Xiphos.Kopis.SpreadBridge.kopis1024_admissibleSeededKeySpreadA4_242

/-- Kopis-768 composed tight QROM selective hybrid confidentiality + experimental U-12 bound
(`M = 10⁶`, `τ = 2⁻⁵¹²`). Discharges spread, `PublishedKeyDfrBound ≤ 2⁻¹¹⁶`, and
`pkeChallengeDfr ≤ 2⁻¹³⁶` conditional on explicit `hSam`, `hfail`, `hTail0` (`2⁻¹⁴⁴`), `hfresh`,
and non-PPT `genMatDistAdvantage` (fixed oracle schedule, projected queries). -/
abbrev kopis768_implicit_hq_tight_spread_dfr_discharged_prob_le :=
  @Xiphos.QROM.kopis768_implicit_hq_tight_spread_dfr_discharged_prob_le

/-- Kopis-1024 composed tight QROM selective hybrid confidentiality + experimental U-12 bound
(`M = 10⁶`, `τ = 2⁻⁵¹²`). Discharges spread, `PublishedKeyDfrBound ≤ 2⁻¹⁴⁵`, and
`pkeChallengeDfr ≤ 2⁻¹⁶⁵` conditional on explicit `hSam`, `hfail`, `hTail0` (`2⁻¹⁷³`), `hfresh`,
and non-PPT `genMatDistAdvantage` (fixed oracle schedule, projected queries). -/
abbrev kopis1024_implicit_hq_tight_spread_dfr_discharged_prob_le :=
  @Xiphos.QROM.kopis1024_implicit_hq_tight_spread_dfr_discharged_prob_le

/-- Kopis-768 QROM selective hybrid confidentiality + experimental U-12 bound with spread and
`εBadKey` discharged via `SpreadBridge` (explicit `hSam` on generated admissible matrices,
`hfresh`, DFR, and statistical `genMatDistAdvantage`; fixed oracle schedule, projected queries). -/
abbrev kopis768_implicit_hq_goodCoins_spread_discharged_prob_le :=
  @Xiphos.Kopis.SpreadBridge.kopis768_implicit_hq_goodCoins_spread_discharged_prob_le

/-- Kopis-1024 QROM selective hybrid confidentiality + experimental U-12 bound with spread and
`εBadKey` discharged via `SpreadBridge` (explicit `hSam` on generated admissible matrices,
`hfresh`, DFR, and statistical `genMatDistAdvantage`; fixed oracle schedule, projected queries). -/
abbrev kopis1024_implicit_hq_goodCoins_spread_discharged_prob_le :=
  @Xiphos.Kopis.SpreadBridge.kopis1024_implicit_hq_goodCoins_spread_discharged_prob_le

/-- Kopis-768 classical-ROM selective hybrid confidentiality + experimental U-12 bound with spread
discharged at `γ = 242` (`εSamVec ≤ 2⁻²⁴³`, `εSamEmb ≤ 2⁻²⁵⁶`, restricted to generated admissible
matrices), explicit `hDFR`/`hAead`/`genMatDistAdvantage`, and all 15 computational terms in
`unifiedCapTotal` coupled back to real unclamped `ucfg`. -/
abbrev kopis768_unified_rom_spread_discharged_242 :=
  @Xiphos.Kopis.SpreadBridge.kopis768_unified_rom_spread_discharged_242

/-- Kopis-1024 classical-ROM selective hybrid confidentiality + experimental U-12 bound with spread
discharged at `γ = 242` (`εSamVec ≤ 2⁻²⁴³`, `εSamEmb ≤ 2⁻²⁵⁶`, restricted to generated admissible
matrices), explicit `hDFR`/`hAead`/`genMatDistAdvantage`, and all 15 computational terms in
`unifiedCapTotal` coupled back to real unclamped `ucfg`. -/
abbrev kopis1024_unified_rom_spread_discharged_242 :=
  @Xiphos.Kopis.SpreadBridge.kopis1024_unified_rom_spread_discharged_242

/-- Tightened implicit-`H_q(ct)` QROM selective hybrid confidentiality + experimental U-12 theorem
eliminating `2(M+1)·q_ss` from `Qct³` and `M` and `q_ss` from `goodCoins` (`48·q_FO²·εDfr`, pays
`4·εBadKey`; fixed oracle schedule, projected queries). -/
abbrev honest_implicit_hq_tight_ind_cca2_u12_prob_le :=
  @Xiphos.QROM.honest_implicit_hq_tight_ind_cca2_u12_prob_le

/-- End-to-end `*Poly` implicit-`H_q(ct)` selective hybrid confidentiality + experimental U-12
replacing all 7 non-`H_FO` random oracles across all 6 Game 3/4 reductions with explicit
`bitVecPolyOraclePMF` tables (`0` loss; fixed oracle schedule, projected queries). -/
abbrev honest_implicit_hq_poly_ind_cca2_u12_prob_le :=
  @Xiphos.QROM.honest_implicit_hq_poly_ind_cca2_u12_prob_le

/-- End-to-end `*Poly` implicit-`H_q(ct)` selective hybrid confidentiality + experimental U-12
(`goodCoins` variant; fixed oracle schedule, projected queries). -/
abbrev honest_implicit_hq_goodCoins_poly_ind_cca2_u12_prob_le :=
  @Xiphos.QROM.honest_implicit_hq_goodCoins_poly_ind_cca2_u12_prob_le

/-- Computable sparse `D_FO` lookup oracle equivalent to `implicitHqRecordedOracle` (Tier 2
`assert_computable +choice`; games still call `implicitHqRecordedOracle`). -/
abbrev implicitHqRecordedOracleSparse := @Xiphos.QROM.implicitHqRecordedOracleSparse

/-- Active `qD = 1` witness for `honest_implicit_hq_goodCoins_ind_cca2_u12_prob_le` with
`1/32 < |LHS| ≤ RHS < 1/4`, `εDfr = 1/2²⁰`, `badPublishedKeyProb = 2047/1048576 ≤ 1/512`, and
`aeadIndCpaAdvantage = 0` (RO answers inert; signal flows through U-12 tweak forgery). -/
abbrev honest_implicit_hq_goodCoins_active_qD1_test :=
  @Xiphos.QROM.honest_implicit_hq_goodCoins_active_qD1_test

/-- Active `qD = 1` witness for `honest_implicit_hq_ind_cca2_u12_prob_le` with
`1/32 < |LHS| ≤ RHS < 1/2`. -/
abbrev honest_implicit_hq_active_qD1_test :=
  @Xiphos.QROM.honest_implicit_hq_active_qD1_test

/-- Implicit-`H_q(ct)` selective hybrid confidentiality + experimental U-12 with seeded single-guess
OW bridged to `mKeyOwCpaGame` plus `samplerDistAdvantage` (fixed `sched`, projected queries). -/
abbrev honest_implicit_hq_goodCoins_ind_cca2_u12_mKeyOwCpa_prob_le :=
  @Xiphos.QROM.honest_implicit_hq_goodCoins_ind_cca2_u12_mKeyOwCpa_prob_le

/-- Conditional Hop 1 → 2 theorem over the reduced 28-field `ReducedLiveHop12Witness` (down from
66 fields; `qD = 0` witness inhabited via `reducedLiveHop12_q0_witness_exists`, which does **not**
satisfy the live theorem's positive-query premise `0 < qRO .H_FO + qRO .H_ss`; empty `msgEnum`
rejects every simulated decapsulation; `εTable13`/`εTable32` remain unreduced and Wave 11/12
`ImplicitHq` bypasses this structure). -/
abbrev reduced_live_hop12_conditional_prob_le :=
  @Xiphos.QROM.reduced_live_hop12_conditional_prob_le

/-- Concrete `M = 2, m = 1, qD = 0, qRO = 0` inhabitance witness for `ReducedLiveHop12Witness`
(fails the live theorem's positive-query premise `0 < qRO .H_FO + qRO .H_ss`). -/
abbrev reducedLiveHop12_q0_witness_exists := @Xiphos.QROM.reducedLiveHop12_q0_witness_exists

end Xiphos.TrustedDefs