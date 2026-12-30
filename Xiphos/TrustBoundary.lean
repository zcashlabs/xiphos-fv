module

public import Xiphos.Meta.AxiomCheck
public import Xiphos.Oracle.Random
public import Xiphos.Params
public import Xiphos.Kopis.Ring
public import Xiphos.Kopis.PKE
public import Xiphos.Kopis.Serialize
public import Xiphos.Kopis.Spread
public import Xiphos.Kopis.CollWeight
public import Xiphos.Kopis.Bridge
public import Xiphos.Kopis.DFR
public import Xiphos.Kopis.DFRBridge
public import Xiphos.Kopis.SpreadBridge
public import Xiphos.Kopis.ConcreteConfigs
public import Xiphos.Spec
public import Xiphos.Batch
public import Xiphos.U12
public import Xiphos.Security.Model
public import Xiphos.Security.WireDecap
public import Xiphos.Security.Game01
public import Xiphos.Security.Game12
public import Xiphos.Security.MLWR
public import Xiphos.Security.Game234
public import Xiphos.Security.Unlinkability
public import Xiphos.Security.DraftUnlinkability
public import Xiphos.Security.QROMBounds
public import Xiphos.Fixtures.Vectors
public import Xiphos.Fixtures.RustVectors
public import Xiphos.Capstones
public import Xiphos.Security.UnifiedROM
public import Xiphos.Security.PrivateCoinsAndCost
public import Xiphos.Security.AdaptiveKEM
public import Xiphos.Security.CiphertextAnonymity
public import Xiphos.QROM.Hilbert
public import Xiphos.QROM.Oracle
public import Xiphos.QROM.O2H
public import Xiphos.QROM.WalshHadamard
public import Xiphos.QROM.CompressedOracle
public import Xiphos.QROM.FailingGracefully
public import Xiphos.QROM.XiphosQROM
public import Xiphos.QROM.Capstones
public import Xiphos.QROM.MultiOracle
public import Xiphos.QROM.InteractiveQROM
public import Xiphos.QROM.SharedTableUnlink
public import Xiphos.QROM.AdaptiveSchedule
public import Xiphos.QROM.HonestExperiment
public import Xiphos.QROM.Resampling
public import Xiphos.QROM.PolyOracle
public import Xiphos.QROM.MixedCompressed
public import Xiphos.QROM.LocalValidation
public import Xiphos.QROM.CandidateExtraction
public import Xiphos.QROM.FailureReduction
public import Xiphos.QROM.UnpublishedAndIntegrity
public import Xiphos.QROM.LiveCapstone
public import Xiphos.QROM.ImplicitHq
public import Xiphos.QROM.ImplicitHqTight
public import Xiphos.QROM.KopisTight
public import Xiphos.QROM.ImplicitHqPoly
public import Xiphos.QROM.SparseDFO
public import Xiphos.QROM.ImplicitHqActiveTest
public import Xiphos.QROM.ResidualReductions
public import Xiphos.QROM.LiveActiveInstance
public import Xiphos.Leakage.ConstantTime
public import Xiphos.Leakage.Stage1CT
public import Xiphos.Leakage.SideChannelBridge
public import Xiphos.TrustedDefs
public import Xiphos.Meta.InhabitanceTests

/-!
# Xiphos Trust Boundary Census

Direct axiom and computability pins for every deliverable endpoint, core correctness theorem,
bridge equation, and computable reduction in the Xiphos formalization. Verified by `CensusCheck`
(`Xiphos/CensusCheck.lean`) and `scripts/check_endpoint_census.sh`.

Organized into three explicit audit tiers (Findings M-06, CF-11):

- **Tier 0 — Trusted Definitions, Bridges & Inhabitance/Regression Witnesses**:
  executable protocol specs, `Spec ↔ Model` bridges, concrete Kopis codecs/parameters,
  `Stage1LeafCTContracts` / `stage1GameLeak` coupling equations, deterministic DFR algebraic
  link, Rust differential vectors, and Berik F-02/F-04/U-12 regression scenarios.
- **Tier 1 — Headline Security Theorems**:
  every top-level classical-ROM IND-CCA2 + U-12, wire-PK `(ρ, b)` unlinkability, and concrete
  Kopis DFR capstone, plus the `Xiphos.TrustedDefs.*` review theorems and compatibility aliases.
- **Tier 2 — Supporting Lemmas & Conditional QROM Redesign**:
  oracle foundations, intermediate game hops, Hilbert/O2H/compressed-oracle machinery,
  conditional live QROM / Wave 11 implicit-`H_q(ct)` capstones and leakage-transfer theorems,
  legacy counterexample witnesses, and computable reduction kernels.
-/

-- ============================================================================
-- Tier 0 — Trusted Definitions, Bridges & Inhabitance/Regression Witnesses
-- ============================================================================

-- Spec, Batch Decapsulation & Berik U-12 executables and bridges
assert_computable Xiphos.Spec.XiphosExpandSecretKey
assert_computable Xiphos.Spec.XiphosDerivePublicKey
assert_computable Xiphos.Spec.XiphosSkToPk
assert_computable Xiphos.Spec.XiphosEncap
assert_computable Xiphos.Spec.XiphosPkeDecrypt
assert_computable Xiphos.Spec.XiphosDecap
assert_computable Xiphos.Spec.ParamPrimitives.toPrimitives
assert_computable Xiphos.Batch.batchPhase1
assert_computable Xiphos.Batch.batchPhase2
assert_computable Xiphos.Batch.batchPhase2Checked
assert_computable Xiphos.Batch.batchDecap
assert_computable Xiphos.U12.DraftedOrderDecap
assert_computable Xiphos.U12.DeferredOrderStage1
assert_computable Xiphos.U12.DeferredOrderStage2
assert_computable Xiphos.U12.DeferredOrderDecap
assert_axioms Xiphos.Spec.xiphosDecap_xiphosEncap_eq
assert_axioms Xiphos.Spec.xiphosDecap_eq_some_iff
assert_axioms Xiphos.Spec.xiphosDecap_rejects_closure_err
assert_axioms Xiphos.Spec.xiphosDecapTrace_fallback_on_err
assert_axioms Xiphos.Spec.xiphosDecap_rejects_mismatched_ct
assert_axioms Xiphos.Spec.xiphosDecap_rejects_non_fo_rand
assert_axioms Xiphos.Spec.xiphosDecap_rejects_modified_ct
assert_axioms Xiphos.Spec.xiphosDecap_rejects_wrong_div
assert_axioms Xiphos.Batch.batchDecap_eq_scalar_xiphosDecap
assert_axioms Xiphos.Batch.batch_shared_phase1_independence
assert_axioms Xiphos.Batch.batch_checked_rejects_mispaired_trial
assert_axioms Xiphos.Batch.batch_checked_rejects_wrong_invocation
assert_axioms Xiphos.Batch.batch_checked_matched_eq_batchPhase2
assert_axioms Xiphos.Batch.batch_cross_trial_isolation
assert_axioms Xiphos.U12.deferredOrder_toResult_eq_draftedOrder
assert_axioms Xiphos.U12.deferredOrder_toResult_eq_draftedOrder_noteDiv
assert_axioms Xiphos.U12.deferredOrder_stage2_implies_fo_valid
assert_axioms Xiphos.U12.deferredOrder_stage2_iff_fo_valid
assert_axioms Xiphos.U12.deferredOrder_botStage1_on_fo_reject
assert_axioms Xiphos.U12.deferredOrder_botStage2_iff
assert_axioms Xiphos.Security.decapU12With_ofPrimitives_eq_deferredOrderDecap

-- Concrete Kopis parameters, codecs, PKE schemes, cardinality & DFR algebraic bridge
assert_axioms Xiphos.Capstones.card_bytes32
assert_axioms Xiphos.Capstones.xiphos768_param_literals
assert_axioms Xiphos.Capstones.xiphos1024_param_literals
assert_axioms Xiphos.Capstones.xiphos768_seed_card_eq
assert_axioms Xiphos.Capstones.xiphos1024_seed_card_eq
assert_axioms Xiphos.Capstones.xiphos768_samples_eq
assert_axioms Xiphos.Capstones.xiphos1024_samples_eq
assert_axioms Xiphos.Capstones.xiphos768_unlink_samples_eq
assert_axioms Xiphos.Capstones.xiphos1024_unlink_samples_eq
assert_axioms Xiphos.Capstones.rom_dfr_hop_sum_eq
assert_axioms Xiphos.Kopis.pkeNoiseQ_coeff_eq_dfrLinearForm
assert_axioms Xiphos.Kopis.kopisMKeyPkeScheme_encrypt_eq
assert_axioms Xiphos.Kopis.kopis_xiphosDecap_xiphosEncap_eq
assert_axioms Xiphos.Kopis.kopis768_xiphosDecap_xiphosEncap_eq
assert_axioms Xiphos.Kopis.kopis1024_xiphosDecap_xiphosEncap_eq
assert_axioms Xiphos.Kopis.kopis_xiphosDecap_xiphosEncap_zero_secrets
assert_axioms Xiphos.QROM.Capstones.xiphos768_qrom_bridge_eq
assert_axioms Xiphos.QROM.Capstones.xiphos1024_qrom_bridge_eq
assert_axioms Xiphos.QROM.Capstones.kopis768_randmat_cbd_helper
assert_axioms Xiphos.QROM.Capstones.kopis1024_randmat_cbd_helper
assert_computable Xiphos.Kopis.pkeKeyGenFromSamples +choice
assert_computable Xiphos.Kopis.pkeEncryptFromNonce +choice
assert_computable Xiphos.Kopis.pkeDecrypt +choice
assert_computable Xiphos.Kopis.kopisMKeyPkeScheme +choice
assert_computable Xiphos.Kopis.kopis768Codec +choice
assert_computable Xiphos.Kopis.kopis1024Codec +choice
assert_computable Xiphos.Kopis.kopisParamPrimitives +choice
assert_computable Xiphos.Kopis.kopisXiphosPrimitives +choice
assert_computable Xiphos.Kopis.kopis768XiphosPrimitives +choice
assert_computable Xiphos.Kopis.kopis1024XiphosPrimitives +choice

-- Stage-1 CT shallow-trace model, real returned loop accumulators & coupled game-leakage bridges
assert_computable Xiphos.Leakage.ctSelect
assert_computable Xiphos.Leakage.ctSelectComp
assert_computable Xiphos.Leakage.branchIf
assert_computable Xiphos.Leakage.memLoad
assert_computable Xiphos.Leakage.memLoadFn
assert_computable Xiphos.Leakage.fixedLoop
assert_computable Xiphos.Leakage.ctEq
assert_computable Xiphos.Leakage.ctEqBytes
assert_computable Xiphos.Leakage.publicTrace
assert_computable Xiphos.Leakage.stage1U12CoreCT
assert_computable Xiphos.Leakage.stage1U12CT
assert_computable Xiphos.Leakage.polyMulCT
assert_computable Xiphos.Leakage.vecDotCT
assert_computable Xiphos.Leakage.matVecMulCT
assert_computable Xiphos.Leakage.compressToR10CT
assert_computable Xiphos.Leakage.compressToRTCT
assert_computable Xiphos.Leakage.decodeMsgPolyCT
assert_computable Xiphos.Leakage.kopis768CodecCT +choice
assert_computable Xiphos.Leakage.kopis1024CodecCT +choice
assert_computable Xiphos.Leakage.kopisStage1CTOps +choice
assert_axioms Xiphos.Leakage.polyMapCT_fst
assert_axioms Xiphos.Leakage.polyMulCT_fst
assert_axioms Xiphos.Leakage.compressToR10CT_fst
assert_axioms Xiphos.Leakage.trustedFixedCostOp_snd
assert_axioms Xiphos.Leakage.trustedFixedCostOp_ct
assert_axioms Xiphos.Leakage.stage1GameLeak_ofStage1CTOps_eq
assert_axioms Xiphos.Leakage.stage1GameLeak_val_eq
assert_axioms Xiphos.Leakage.stage1GameLeak_stage2_eq_decapU12With
assert_axioms Xiphos.Leakage.stage1GameLeak_eq_publicStage1Trace
assert_axioms Xiphos.Leakage.queriedStage1Trace_eq_publicStage1Trace
assert_axioms Xiphos.Leakage.decapU12Game0LeakComp_bind_eq

-- Live QROM candidate extractor, simulator oracle & secret-free HHM22 reduction adapter
assert_computable Xiphos.QROM.firstCandidate
assert_computable Xiphos.QROM.liveSimOracleFull +choice
assert_computable Xiphos.QROM.mkSecretFreeMFfpNgAdv +choice

-- Fixtures & Berik F-02/F-04/U-12 regression scenarios (Xiphos/Fixtures/Vectors.lean)
assert_axioms Xiphos.Fixtures.berik_six_after_success_scenarios
assert_axioms Xiphos.Fixtures.f04_note_after_decrypt_0_scenario
assert_axioms Xiphos.Fixtures.u12_botStage2_fixture_scenario
assert_computable Xiphos.Fixtures.BrokenClosureOnlyDecap
assert_computable Xiphos.Fixtures.BrokenClosureOnlyNoteDecap
assert_computable Xiphos.Fixtures.fixturePrimitives
assert_computable Xiphos.Fixtures.fixtureNoteLayer

-- Kernel-Checked Bit-Exact Rust Differential Vectors (Xiphos/Fixtures/RustVectors.lean)
assert_axioms Xiphos.Fixtures.RustVectors.compressToR10_matches_rust
assert_axioms Xiphos.Fixtures.RustVectors.compressToRT768_matches_rust
assert_axioms Xiphos.Fixtures.RustVectors.compressToRT1024_matches_rust
assert_axioms Xiphos.Fixtures.RustVectors.decodeMsg768_matches_rust
assert_axioms Xiphos.Fixtures.RustVectors.decodeMsg1024_matches_rust
assert_axioms Xiphos.Fixtures.RustVectors.pack10Group_vectors_match_rust
assert_axioms Xiphos.Fixtures.RustVectors.elem10_full_periodic_matches_rust
assert_axioms Xiphos.Fixtures.RustVectors.encap3_pk_992_matches_rust
assert_axioms Xiphos.Fixtures.RustVectors.keygen0_pk_splice_matches_rust
assert_axioms Xiphos.Fixtures.RustVectors.elem4_encap0_full_matches_rust
assert_axioms Xiphos.Fixtures.RustVectors.elem4_slices_match_rust
assert_axioms Xiphos.Fixtures.RustVectors.encap0_ct_splice_matches_rust
assert_axioms Xiphos.Fixtures.RustVectors.pack6Group_vectors_match_rust
assert_axioms Xiphos.Fixtures.RustVectors.elem6_full_periodic_matches_rust
assert_axioms Xiphos.Fixtures.RustVectors.elem1_encap0_randomness_matches_rust
assert_axioms Xiphos.Fixtures.RustVectors.polyMul_n4_matches_rust
assert_axioms Xiphos.Fixtures.RustVectors.polyMul_n8_matches_rust
assert_axioms Xiphos.Fixtures.RustVectors.monomial_mul_lt
assert_axioms Xiphos.Fixtures.RustVectors.monomial_mul_ge
assert_axioms Xiphos.Fixtures.RustVectors.polyMul_n256_wrap_monomial_matches_rust
assert_axioms Xiphos.Fixtures.RustVectors.polyMul_n256_sparse_matches_rust
assert_axioms Xiphos.Fixtures.RustVectors.toyKopis768_pke_matches_rust
assert_axioms Xiphos.Fixtures.RustVectors.nz_witness_inputs_nonzero
assert_axioms Xiphos.Fixtures.RustVectors.nz_pkeNoiseP_bounds
assert_axioms Xiphos.Fixtures.RustVectors.xiphos768_nonzero_pke_roundtrip
assert_axioms Xiphos.Fixtures.RustVectors.xiphos768_nonzero_bridge_nonvacuity
assert_computable Xiphos.Fixtures.RustVectors.toyKopis768Params
assert_computable Xiphos.Fixtures.RustVectors.nzMatA
assert_computable Xiphos.Fixtures.RustVectors.nzSecS
assert_computable Xiphos.Fixtures.RustVectors.nzSecSPrime
assert_computable Xiphos.Fixtures.RustVectors.nzBridgeOracles

-- Machine-Checked Inhabitance, Structural Smoke-Test & Regression Witnesses
-- (Xiphos/Meta/InhabitanceTests.lean)
assert_axioms Xiphos.Meta.InhabitanceTests.kopis768_unified_rom_ind_cca2_u12_inst
assert_axioms Xiphos.Meta.InhabitanceTests.kopis768_unified_rom_capstone_inst
assert_axioms Xiphos.Meta.InhabitanceTests.kopis1024_unified_rom_capstone_inst
assert_axioms Xiphos.Meta.InhabitanceTests.kopis768_honest_live_qrom_inst
assert_axioms Xiphos.Meta.InhabitanceTests.c1_probHonestGame0_eq_half
assert_axioms Xiphos.Meta.InhabitanceTests.c1_live_hop12_inst
assert_axioms Xiphos.Meta.InhabitanceTests.c1_ffpGame_pinned_eq
assert_axioms Xiphos.Meta.InhabitanceTests.c1_honest_live_qrom_inst
assert_axioms Xiphos.Meta.InhabitanceTests.c2_q_kdf_eq_zero
assert_axioms Xiphos.Meta.InhabitanceTests.c2_simCandSsSet_card_le
assert_axioms Xiphos.Meta.InhabitanceTests.c2_game25_vs_game275_gap_true
assert_axioms Xiphos.Meta.InhabitanceTests.c2_live_game25_to_game275_inst
assert_axioms Xiphos.Meta.InhabitanceTests.c2_live_game275_to_game3_inst
assert_axioms Xiphos.Meta.InhabitanceTests.c2_probHonestGame3_eq_game3Gen_inst
assert_axioms Xiphos.Meta.InhabitanceTests.romWeak_worstCase_dfr_false
assert_axioms Xiphos.Meta.InhabitanceTests.romWeak_keyAveraged_dfr_le_half
assert_axioms Xiphos.Meta.InhabitanceTests.romWeak_unified_rom_inst
assert_axioms Xiphos.Meta.InhabitanceTests.polyMapCT_nonzero_check
assert_axioms Xiphos.Meta.InhabitanceTests.polyMulCT_nonzero_check
assert_axioms Xiphos.Meta.InhabitanceTests.compressToR10CT_nonzero_check
assert_axioms Xiphos.Meta.InhabitanceTests.kopis768_stage1GameLeak_wired_eq
assert_axioms Xiphos.Meta.InhabitanceTests.romWeak_leakage_augmented_rom_inst
assert_axioms Xiphos.Meta.InhabitanceTests.canonicalWeakFfp_recorded_hybrid_q1_inst

-- ============================================================================
-- Wave 11 Implicit-H_q(ct) Assumption Predicates & Core Simulator Definitions (Tier 0 audit surface)
assert_computable Xiphos.QROM.firstGoodPublishedIdx +choice
assert_computable Xiphos.QROM.hSsOfQ +choice
assert_axioms Xiphos.QROM.SeedAvgUnpubSpreadBound
assert_axioms Xiphos.QROM.PublishedKeySpreadBound
assert_axioms Xiphos.QROM.badPublishedKeyProb
assert_axioms Xiphos.QROM.PublishedKeyDfrBound
assert_axioms Xiphos.QROM.publishedKeyDfrAvg_eq
assert_axioms Xiphos.QROM.implicitHqRecordedOracle
assert_axioms Xiphos.QROM.KWiseUniform
assert_axioms Xiphos.Kopis.collWeight
assert_axioms Xiphos.Kopis.pairCollWeight

-- Tier 1 — Headline Security Theorems
-- ============================================================================

-- Unified Classical-ROM IND-CCA2 + Berik U-12 (abstract + concrete Kopis-768/1024)
assert_axioms Xiphos.Security.xiphos_unified_rom_ind_cca2_u12_prob_le
assert_axioms Xiphos.Security.xiphos_unified_rom_ind_cca2_u12_tight_prob_le
assert_axioms Xiphos.Security.xiphos_unified_rom_guess_prob_le
assert_axioms Xiphos.Security.unified_rom_capstone_of
assert_axioms Xiphos.Security.xiphos768_unified_rom_capstone
assert_axioms Xiphos.Security.xiphos1024_unified_rom_capstone
assert_axioms Xiphos.Capstones.xiphos768_unified_rom_capstone
assert_axioms Xiphos.Capstones.xiphos1024_unified_rom_capstone
assert_axioms Xiphos.Capstones.xiphos768_unified_rom_capstone_of_dfr
assert_axioms Xiphos.Capstones.xiphos1024_unified_rom_capstone_of_dfr
assert_axioms Xiphos.Capstones.xiphos768_u12_zero_s_leakage_capstone
assert_axioms Xiphos.Capstones.xiphos1024_u12_zero_s_leakage_capstone
assert_axioms Xiphos.Capstones.xiphos768_finite_security
assert_axioms Xiphos.Capstones.xiphos1024_finite_security

-- Adaptive Classical-ROM Unlinkability
assert_axioms Xiphos.Security.adaptive_unlinkability_prob_le
assert_axioms Xiphos.Security.adaptive_unlinkability_matrix_mlwr_prob_le
assert_axioms Xiphos.Security.adaptive_seeded_unlinkability_prob_le
assert_axioms Xiphos.Security.unlink_seeded_true_decouple_prob_le
assert_axioms Xiphos.Security.const_genMat_hides_seed_from_matrix_view
assert_axioms Xiphos.Capstones.xiphos768_unlinkability_capstone
assert_axioms Xiphos.Capstones.xiphos1024_unlinkability_capstone

-- Wire-PK (ρ, b) Interactive QROM Unlinkability Capstones (rewired in Wave 10 to seeded MLWR)
assert_axioms Xiphos.QROM.xiphos_interactive_qrom_seeded_unlinkability_prob_le
assert_axioms Xiphos.QROM.xiphos_interactive_qrom_seeded_unlinkability_raw_prob_le
assert_axioms Xiphos.QROM.Capstones.xiphos768_qrom_unlinkability_capstone
assert_axioms Xiphos.QROM.Capstones.xiphos1024_qrom_unlinkability_capstone

-- Legacy matrix-only interactive QROM unlinkability (retained for API compatibility)
assert_axioms Xiphos.QROM.xiphos_interactive_qrom_unlinkability_prob_le
assert_axioms Xiphos.QROM.xiphos_interactive_qrom_unlinkability_raw_prob_le

-- Constant-Time Leakage Transfer & Non-CT Converse Attacks
assert_axioms Xiphos.Leakage.leakage_augmented_rom_ind_cca2_prob_le
assert_axioms Xiphos.Leakage.leakage_augmented_qrom_ind_cca2_prob_le
assert_axioms Xiphos.Leakage.branching_closure_recovers_pc_oracle
assert_axioms Xiphos.Leakage.branching_closure_distinguishes_behind_botStage1

-- Kopis Discrete Chernoff/MGF DFR Capstones (conditional on explicit hmarg)
assert_axioms Xiphos.Kopis.kopis_pke_decrypt_fail_prob_le_of_independence
assert_axioms Xiphos.Kopis.kopis768_pke_decrypt_fail_prob_le_of_independence
assert_axioms Xiphos.Kopis.kopis1024_pke_decrypt_fail_prob_le_of_independence
assert_axioms Xiphos.Kopis.kopis_pke_union_bound_over_keys_fixed_msg
assert_axioms Xiphos.Kopis.kopis768_pke_multi_key_fixed_msg_union_bound
assert_axioms Xiphos.Kopis.kopis1024_pke_multi_key_fixed_msg_union_bound
assert_axioms Xiphos.Kopis.kopis768_cbd_dfr_error_bound
assert_axioms Xiphos.Kopis.kopis1024_cbd_dfr_error_bound
assert_axioms Xiphos.Kopis.kopis768_chernoff_dfr_rom_bridge_error_bound
assert_axioms Xiphos.Kopis.kopis1024_chernoff_dfr_rom_bridge_error_bound
assert_axioms Xiphos.Kopis.kopis768_chernoff_dfr_qrom_cliff_error_bound
assert_axioms Xiphos.Kopis.kopis1024_chernoff_dfr_qrom_cliff_error_bound

-- Review theorems and compatibility aliases (Xiphos.ReviewSurface and Xiphos.TrustedDefs)
assert_axioms Xiphos.TrustedDefs.xiphos_unified_rom_ind_cca2_u12_prob_le
assert_axioms Xiphos.TrustedDefs.xiphos768_unified_rom_capstone_of_dfr
assert_axioms Xiphos.TrustedDefs.xiphos1024_unified_rom_capstone_of_dfr
assert_axioms Xiphos.TrustedDefs.xiphos768_unified_rom_capstone
assert_axioms Xiphos.TrustedDefs.xiphos1024_unified_rom_capstone
assert_axioms Xiphos.TrustedDefs.xiphos768_unlinkability_capstone
assert_axioms Xiphos.TrustedDefs.xiphos1024_unlinkability_capstone
assert_axioms Xiphos.TrustedDefs.adaptive_seeded_unlinkability_prob_le
assert_axioms Xiphos.TrustedDefs.xiphos_interactive_qrom_seeded_unlinkability_prob_le
assert_axioms Xiphos.TrustedDefs.xiphos768_qrom_unlinkability_capstone
assert_axioms Xiphos.TrustedDefs.xiphos1024_qrom_unlinkability_capstone
assert_axioms Xiphos.TrustedDefs.canonicalMFfpNgGameOfCfg
assert_axioms Xiphos.TrustedDefs.live_hop12_conditional_prob_le
assert_axioms Xiphos.TrustedDefs.honest_live_qrom_ind_cca2_u12_prob_le
assert_axioms Xiphos.TrustedDefs.xiphos768_live_qrom_ind_cca2_u12_conditional_of_hop12
assert_axioms Xiphos.TrustedDefs.xiphos1024_live_qrom_ind_cca2_u12_conditional_of_hop12
assert_axioms Xiphos.TrustedDefs.xiphos768_qrom_stat_overhead_arith
assert_axioms Xiphos.TrustedDefs.xiphos1024_qrom_stat_overhead_arith
assert_axioms Xiphos.TrustedDefs.xiphos768_hhm22_vs_hhk17_conditional_arith
assert_axioms Xiphos.TrustedDefs.kopis768_randmat_cbd_helper
assert_axioms Xiphos.TrustedDefs.kopis1024_randmat_cbd_helper
assert_axioms Xiphos.TrustedDefs.xiphos_interactive_qrom_unlinkability_prob_le
assert_axioms Xiphos.TrustedDefs.leakage_augmented_rom_ind_cca2_prob_le
assert_axioms Xiphos.TrustedDefs.leakage_augmented_qrom_ind_cca2_prob_le
assert_axioms Xiphos.TrustedDefs.canonical_mFfpNg_kopis_no_cliff
assert_axioms Xiphos.TrustedDefs.not_fixedKeySeededSpreadAssumptionA4_of_pos
assert_axioms Xiphos.TrustedDefs.legacy_liveHop12_kdf_mismatch_unsat
assert_axioms Xiphos.TrustedDefs.legacy_liveHop12_coll_drop_unsat
assert_axioms Xiphos.TrustedDefs.legacy_liveHop12_c2_gap_unsat
assert_axioms Xiphos.TrustedDefs.legacy_liveHop12_c2_gap_hyps_sat
assert_axioms Xiphos.TrustedDefs.colliding_pke_simCandSsSet_ge_two
assert_axioms Xiphos.TrustedDefs.const_genMat_hides_seed_from_matrix_view
assert_axioms Xiphos.TrustedDefs.isCT_pure_accepts_secret_branch
assert_axioms Xiphos.TrustedDefs.vacuous_empty_contracts_leak_nil

-- ============================================================================
-- Tier 2 — Supporting Lemmas & Computable Reductions
-- ============================================================================

-- Oracle foundation (Xiphos/Oracle/Random.lean)
assert_axioms Xiphos.Oracle.MultiOracleComp.hits_prob_le
assert_axioms Xiphos.Oracle.MultiOracleComp.projCollision_prob_le
assert_axioms Xiphos.Oracle.MultiOracleComp.collision_prob_le
assert_axioms Xiphos.Oracle.MultiOracleComp.event_prob_le_of_hit
assert_axioms Xiphos.Oracle.MultiOracleComp.event_prob_le_of_projCollision
assert_axioms Xiphos.Oracle.MultiOracleComp.event_prob_le_of_collision

-- Parameters, domain separation, Finding F-01, Kopis ring & PKE (Xiphos/Params.lean, Kopis/*)
assert_axioms Xiphos.allDomSeps_valid
assert_axioms Xiphos.allDomSeps_nodup
assert_axioms Xiphos.xiphosDomSeps_disjoint_kopisDomSeps
assert_axioms Xiphos.f01_kopis_xiphos_matSeed_eq
assert_axioms Xiphos.f01_kopis_pk_links_xiphos_rho
assert_axioms Xiphos.f01_distinct_domsep_separates_queries
assert_axioms Xiphos.Kopis.vecDot_matTranspose_mul
assert_axioms Xiphos.Kopis.abs_compressToRpErr_le
assert_axioms Xiphos.Kopis.abs_compressToRTErr_le
assert_axioms Xiphos.Kopis.pkeNoiseQ_eq_shift_mul_pkeNoiseP
assert_axioms Xiphos.Kopis.pkeDecrypt_pkeEncrypt_eq_of_noiseP_bounds
assert_axioms Xiphos.Kopis.pkeDecrypt_pkeEncrypt_eq_of_abs_noiseP_lt
assert_axioms Xiphos.Kopis.pkeDecrypt_pkeEncrypt_eq_of_noiseQ_bounds
assert_axioms Xiphos.Kopis.pkeDecrypt_pkeEncrypt_eq_of_abs_noiseQ_lt
assert_axioms Xiphos.Kopis.pkeDecrypt_pkeEncrypt_seed_eq
assert_axioms Xiphos.Kopis.pkeDecrypt_pkeEncrypt_zero_secrets

-- ROM Games 0 -> 1 -> 2 & Theorem 1 Zero-s Leakage (Xiphos/Security/Game01.lean, Game12.lean)
assert_axioms Xiphos.Security.game01_eq_of_no_break
assert_axioms Xiphos.Security.game01_hit_of_log_prob_le
assert_axioms Xiphos.Security.game01_bad_prob_le
assert_axioms Xiphos.Security.game01_hop_prob_le
assert_axioms Xiphos.Security.game01_hop_prob_le_256
assert_axioms Xiphos.Security.u12_sim_eq_real_of_no_break
assert_axioms Xiphos.Security.u12_cca_sim_eq_real_of_no_break
assert_axioms Xiphos.Security.game12_ctCollision_prob_le
assert_axioms Xiphos.Security.game12_pkCollision_prob_le
assert_axioms Xiphos.Security.game12_dfr_prob_le
assert_axioms Xiphos.Security.pke_fail_prob_le_maxKeyDfr
assert_axioms Xiphos.Security.decapU12Game1Suffix_prob_le
assert_axioms Xiphos.Security.decapU12Game1Comp_unmatched_prob_le
assert_axioms Xiphos.Security.game12_hop_prob_le
assert_axioms Xiphos.Security.game12_hop_prob_le_of_maxKeyDfr
assert_axioms Xiphos.Security.u12_zero_s_leakage_prob_le
assert_computable Xiphos.Security.game01Reduction +choice
assert_computable Xiphos.Security.simDecapU12 +choice
assert_computable Xiphos.Security.simDecapU12Oracle +choice
assert_computable Xiphos.Security.game12Reduction +choice
assert_computable Xiphos.Security.game12CcaReduction +choice

-- Multi-Sample MLWR, Games 2 -> 3 -> 4 & Unlinkability (MLWR.lean, Game234.lean, Unlinkability.lean)
assert_axioms Xiphos.Security.mlwr_oneshot_replace_keys_prob_le
assert_axioms Xiphos.Security.mlwrAdvantage_ofSeeded_le
assert_axioms Xiphos.Security.decapU12Game0Comp_runTables_eq_decapU12With
assert_axioms Xiphos.Security.decapU12Game0Comp_ofPrimitives_runTables_eq_deferredOrderDecap
assert_axioms Xiphos.Security.mKey_listOwCpa_prob_le
assert_axioms Xiphos.Security.mKey_owCpa_prob_le
assert_axioms Xiphos.Security.game23_hop_prob_le
assert_axioms Xiphos.Security.game34_hop_prob_le
assert_axioms Xiphos.Security.game4_aead_indCpa_prob_le
assert_axioms Xiphos.Security.game24_combined_prob_le
assert_axioms Xiphos.Security.game24_indCpa_tight_prob_le
assert_axioms Xiphos.Security.game24_guess_prob_le
assert_axioms Xiphos.Security.diversified_pk_unlinkability_prob_le
assert_axioms Xiphos.Security.draft_3key_unlinkability_prob_le
assert_axioms Xiphos.Security.unlinkability_matSeed_hit_prob_le
assert_axioms Xiphos.Security.unlink_rom_decouple_prob_le
assert_axioms Xiphos.Security.unlinkIdealView_false_eq_true
assert_axioms Xiphos.Security.unlinkIdealAdvantage_eq_zero
assert_axioms Xiphos.Security.f01_leaked_matSeed_links_keys
assert_computable Xiphos.Security.mlwrScalarSamples
assert_computable Xiphos.Security.mKeyKeysReductionCore
assert_computable Xiphos.Security.mKeyCtReductionCore
assert_computable Xiphos.Security.extractDisagreementQuery
assert_computable Xiphos.Security.unlinkViewFromPair
assert_computable Xiphos.Security.unlinkDist0Core
assert_computable Xiphos.Security.unlinkDist1Core
assert_computable Xiphos.Security.f01LinkabilityAttack
assert_computable Xiphos.Security.game23Extractor +choice
assert_computable Xiphos.Security.game23KdfExtractor +choice
assert_computable Xiphos.Security.game23ExtractMessages +choice
assert_computable Xiphos.Security.game23ExtractKdfSeeds +choice

-- QROM DFR Crossover Bounds (Xiphos/Security/QROMBounds.lean)
assert_axioms Xiphos.Security.QROMBounds.qrom_dfr_crossover_error_bound
assert_axioms Xiphos.Security.QROMBounds.xiphos768_qrom_dfr_crossover_error_bound
assert_axioms Xiphos.Security.QROMBounds.xiphos768_qrom_dfr_q48_error_bound
assert_axioms Xiphos.Security.QROMBounds.xiphos768_qrom_dfr_q64_error_bound
assert_axioms Xiphos.Security.QROMBounds.xiphos1024_qrom_dfr_crossover_error_bound
assert_axioms Xiphos.Security.QROMBounds.xiphos1024_qrom_dfr_q48_error_bound
assert_axioms Xiphos.Security.QROMBounds.xiphos1024_qrom_dfr_q64_error_bound

-- Kopis Serialization, CBD Spread & Spread Helpers (Xiphos/Kopis/{Serialize,Spread,Bridge}.lean)
assert_axioms Xiphos.Kopis.kopis768_ephemeral_min_entropy_error_bound
assert_axioms Xiphos.Kopis.kopis1024_ephemeral_min_entropy_error_bound
assert_axioms Xiphos.Kopis.kopis768_uniform_spread_error_bound
assert_axioms Xiphos.Kopis.kopis1024_uniform_spread_error_bound
assert_axioms Xiphos.Kopis.kopis_gamma_spread_of_mlwr_error_bound
assert_axioms Xiphos.Kopis.kopis768_gamma_spread_of_mlwr_error_bound
assert_axioms Xiphos.Kopis.kopis1024_gamma_spread_of_mlwr_error_bound
assert_axioms Xiphos.Kopis.kopis_mlwr_oneshot_replace_keys_prob_le
assert_axioms Xiphos.Kopis.kopis_mKey_listOwCpa_prob_le
assert_axioms Xiphos.Kopis.kopis768_mKey_owCpa_prob_le
assert_axioms Xiphos.Kopis.kopis1024_mKey_owCpa_prob_le
assert_axioms Xiphos.Kopis.splitBytes_concatBytes
assert_axioms Xiphos.Kopis.concatBytes_splitBytes
assert_axioms Xiphos.Kopis.deserializeElem10_serializeElem10
assert_axioms Xiphos.Kopis.serializeElem10_deserializeElem10
assert_axioms Xiphos.Kopis.serializeElem10_bijective
assert_axioms Xiphos.Kopis.deserializeElem4_serializeElem4
assert_axioms Xiphos.Kopis.serializeElem4_deserializeElem4
assert_axioms Xiphos.Kopis.serializeElem4_bijective
assert_axioms Xiphos.Kopis.deserializeElem6_serializeElem6
assert_axioms Xiphos.Kopis.serializeElem6_deserializeElem6
assert_axioms Xiphos.Kopis.serializeElem6_bijective
assert_axioms Xiphos.Kopis.deserializeElem1_serializeElem1
assert_axioms Xiphos.Kopis.serializeElem1_deserializeElem1
assert_axioms Xiphos.Kopis.serializeElem1_bijective
assert_axioms Xiphos.Kopis.deserializeVec10_serializeVec10
assert_axioms Xiphos.Kopis.serializeVec10_deserializeVec10
assert_axioms Xiphos.Kopis.serializeVec10_bijective
assert_axioms Xiphos.Kopis.kopis768_every_992_byte_pk_valid
assert_axioms Xiphos.Kopis.kopis1024_every_1312_byte_pk_valid
assert_axioms Xiphos.Kopis.serializeCt768_bijective
assert_axioms Xiphos.Kopis.serializeCt1024_bijective
assert_axioms Xiphos.Kopis.kopis768_card_vecRP
assert_axioms Xiphos.Kopis.kopis1024_card_vecRP
assert_axioms Xiphos.Kopis.kopis768_card_pkeCiphertext
assert_axioms Xiphos.Kopis.kopis1024_card_pkeCiphertext
assert_axioms Xiphos.Kopis.cbd_max_prob_eq
assert_axioms Xiphos.Kopis.cbdPMF_max_prob_eq
assert_axioms Xiphos.Kopis.cbd8_max_prob_eq
assert_axioms Xiphos.Kopis.cbd6_max_prob_eq
assert_axioms Xiphos.Kopis.kopis_isGammaSpread_of_mlwr_bound
assert_axioms Xiphos.Kopis.IsSeededPkeGammaSpread.gamma_le_256
assert_axioms Xiphos.Kopis.pkeEncryptFromNonce_zero_pk_const
assert_axioms Xiphos.Kopis.not_isSeededPkeGammaSpread_pkeEncryptFromNonce_of_pos
assert_axioms Xiphos.Kopis.not_fixedKeySeededSpreadAssumptionA4_of_pos
assert_axioms Xiphos.Kopis.not_admissible_zero_pk_of_admissibleKeySeededSpreadA4
assert_axioms Xiphos.Kopis.kopis_admissible_seeded_spread_to_byte_hSpread
-- Kopis Key-Averaged Coin-Collision Weight (Xiphos/Kopis/CollWeight.lean)
assert_axioms Xiphos.Kopis.coinSpreadProb_eq_collProb
assert_axioms Xiphos.Kopis.coinSpreadWeight_eq_collWeight
assert_axioms Xiphos.Kopis.pairCollProb_le_avg_collProb
assert_axioms Xiphos.Kopis.pairCollWeight_le_collWeight
assert_axioms Xiphos.Kopis.collProb_le_of_isGammaSpread
assert_axioms Xiphos.Kopis.collWeight_le_of_isSpread
assert_axioms Xiphos.Kopis.collWeight_le_of_admissible_and_bad
assert_axioms Xiphos.Kopis.kopis_collWeight_le_of_admissibleA4
assert_axioms Xiphos.Kopis.kopis_collWeight_prob_le
assert_axioms Xiphos.Kopis.kopis768_collWeight_error_bound
assert_axioms Xiphos.Kopis.kopis1024_collWeight_error_bound
assert_axioms Xiphos.Kopis.kopis768_pairCollWeight_error_bound
assert_axioms Xiphos.Kopis.kopis1024_pairCollWeight_error_bound
assert_axioms Xiphos.Kopis.kopis_collWeight_of_mlwr_error_bound
assert_axioms Xiphos.Kopis.kopis1024_id_mat_vecBPrime_const
assert_axioms Xiphos.Kopis.kopisIdealHkgKeyDist_eq_indep
assert_axioms Xiphos.Kopis.kopis_idealHkg_to_modelKeyDist_le
assert_axioms Xiphos.Kopis.compressToRTCoeff_sub_encodeMsgCoeff
assert_axioms Xiphos.Kopis.compressToRT_sub_encodeMsgPoly
assert_axioms Xiphos.Kopis.kopis_maskMsg_bijective
assert_axioms Xiphos.Kopis.pkeEncryptFromNonce_cm_eq_kopisMaskMsg
assert_computable Xiphos.Kopis.serializeElem10
assert_computable Xiphos.Kopis.deserializeElem10
assert_computable Xiphos.Kopis.serializeElem4
assert_computable Xiphos.Kopis.deserializeElem4
assert_computable Xiphos.Kopis.serializeElem6
assert_computable Xiphos.Kopis.deserializeElem6
assert_computable Xiphos.Kopis.serializeElem1
assert_computable Xiphos.Kopis.deserializeElem1
assert_computable Xiphos.Kopis.serializeVec10
assert_computable Xiphos.Kopis.deserializeVec10
assert_computable Xiphos.Kopis.serializePk768
assert_computable Xiphos.Kopis.deserializePk768
assert_computable Xiphos.Kopis.serializePk1024
assert_computable Xiphos.Kopis.deserializePk1024
assert_computable Xiphos.Kopis.serializeCt768
assert_computable Xiphos.Kopis.deserializeCt768
assert_computable Xiphos.Kopis.serializeCt1024
assert_computable Xiphos.Kopis.deserializeCt1024
assert_computable Xiphos.Kopis.cbdVal
assert_computable Xiphos.Kopis.cbdCoeffQ
assert_computable Xiphos.Kopis.cbdFlatToSecretVec
assert_computable Xiphos.Kopis.encodeMsgTCoeff
assert_computable Xiphos.Kopis.encodeMsgTPoly
assert_computable Xiphos.Kopis.kopisMaskMsg
assert_computable Xiphos.Kopis.cbdWeight +choice
assert_computable Xiphos.Kopis.kopisEncVecMlwrConfig +choice
assert_computable Xiphos.Kopis.kopisSpreadDistinguisherCore +choice
assert_computable Xiphos.Kopis.kopisKeyMlwrConfig +choice

-- Unified Single-Adversary ROM Supporting Hops & Reductions (Xiphos/Security/UnifiedROM.lean)
assert_axioms Xiphos.Security.runRandom_collision_prob_le_of_init
assert_axioms Xiphos.Security.runRandom_single_target_hit_prob_le
assert_axioms Xiphos.Security.runRandom_anyKdfSsHit_prob_le
assert_axioms Xiphos.Security.unified_game01_hop_prob_le
assert_axioms Xiphos.Security.unified_game12_hop_prob_le
assert_axioms Xiphos.Security.unified_game13_hop_prob_le
assert_axioms Xiphos.Security.unified_game23_hop_prob_le
assert_axioms Xiphos.Security.unified_game34_hop_prob_le
assert_axioms Xiphos.Security.unified_game04_hop_prob_le
assert_axioms Xiphos.Security.xiphos768_unified_samples_eq
assert_axioms Xiphos.Security.xiphos1024_unified_samples_eq
assert_computable Xiphos.Security.game01Budget
assert_computable Xiphos.Security.ccaGame1Budget
assert_computable Xiphos.Security.game2Budget
assert_computable Xiphos.Security.decap1UnitBudget
assert_computable Xiphos.Security.simDecapUnitBudget
assert_computable Xiphos.Security.initLog01 +choice
assert_computable Xiphos.Security.toGame01Comp +choice
assert_computable Xiphos.Security.toGame12Adversary +choice
assert_computable Xiphos.Security.queryPubPkhFin +choice
assert_computable Xiphos.Security.toGame2Comp +choice
assert_computable Xiphos.Security.toGame2Adversary +choice
assert_computable Xiphos.Security.guardCtStar +choice
assert_computable Xiphos.Security.guardCtStarCollect +choice
assert_computable Xiphos.Security.guardCtStarTrack +choice
assert_computable Xiphos.Security.toGuardedUnifiedAdversary +choice
assert_computable Xiphos.Security.toGuardedGame2Adversary +choice
assert_computable Xiphos.Security.detectDirectChalHit +choice
assert_computable Xiphos.Security.pkLog +choice
assert_computable Xiphos.Security.decapU12Game1SuffixSkipChalFo +choice
assert_computable Xiphos.Security.decapU12Game1CompSkipChalFo +choice
assert_computable Xiphos.Security.compileCcaGame1SkipChalFo +choice

-- QROM Hilbert Space, Superposition Oracles & Standard / Semi-Classical O2H
assert_axioms Xiphos.QROM.o2h_with_dist_prob_le
assert_axioms Xiphos.QROM.o2h_dist_prob_le
assert_axioms Xiphos.QROM.o2h_avg_dist_prob_le
assert_axioms Xiphos.QROM.o2h_bitVec_dist_prob_le
assert_axioms Xiphos.QROM.semiclassical_o2h_with_prob_le
assert_axioms Xiphos.QROM.semiclassical_o2h_prob_le
assert_axioms Xiphos.QROM.semiclassical_o2h_punctured_prob_le
assert_axioms Xiphos.QROM.semiclassical_o2h_bitVec_prob_le
assert_axioms Xiphos.QROM.quantum_hidden_fiber_with_prob_le
assert_axioms Xiphos.QROM.quantum_hidden_point_prob_le
assert_axioms Xiphos.QROM.quantum_hidden_point_256_prob_le
assert_axioms Xiphos.QROM.quantum_hidden_point_bitVec_prob_le
assert_axioms Xiphos.QROM.quantum_hidden_prefix_prob_le
assert_axioms Xiphos.QROM.quantum_hidden_prefix_256_prob_le
assert_axioms Xiphos.QROM.quantum_hidden_prefix_bitVec_prob_le
assert_axioms Xiphos.QROM.abs_measProb_sub_le
assert_axioms Xiphos.QROM.abs_measProb_sub_le_of_norm_eq
assert_axioms Xiphos.QROM.xorOracle_isUnitary
assert_axioms Xiphos.QROM.bitVecXorOracle_isUnitary
assert_axioms Xiphos.QROM.norm_xorOracle_sub_le
assert_axioms Xiphos.QROM.norm_bitVecXorOracle_sub_le
assert_axioms Xiphos.QROM.qalg_diff_norm_le_sum_queryProj
assert_axioms Xiphos.QROM.puncturedFindProb_eq_sum
assert_axioms Xiphos.QROM.semiclassical_o2h_norm_le
assert_computable Xiphos.QROM.coordProj +choice
assert_computable Xiphos.QROM.xorOracle +choice
assert_computable Xiphos.QROM.bitVecXorOracle +choice
assert_computable Xiphos.QROM.queryProj +choice
assert_computable Xiphos.QROM.stateBeforeQueryWith +choice
assert_computable Xiphos.QROM.runQAlgWith +choice
assert_computable Xiphos.QROM.stateBeforeQuery +choice
assert_computable Xiphos.QROM.runQAlg +choice
assert_computable Xiphos.QROM.stateBeforeQueryBitVec +choice
assert_computable Xiphos.QROM.runQAlgBitVec +choice
assert_computable Xiphos.QROM.puncturedStateBeforeQueryWith +choice
assert_computable Xiphos.QROM.runPuncturedWith +choice
assert_computable Xiphos.QROM.puncturedStateBeforeQuery +choice
assert_computable Xiphos.QROM.runPunctured +choice
assert_computable Xiphos.QROM.puncturedStateBeforeQueryBitVec +choice
assert_computable Xiphos.QROM.runPuncturedBitVec +choice

-- Walsh-Hadamard & Zhandry/CFHL21/DFMS22 Compressed Random Oracle
assert_axioms Xiphos.QROM.commutator_extract_error_bound
assert_axioms Xiphos.QROM.dbRel_hit_prob_le
assert_axioms Xiphos.QROM.qrom_collision_prob_le
assert_axioms Xiphos.QROM.commutator_compSuffix_error_bound
assert_axioms Xiphos.QROM.online_extract_error_bound
assert_axioms Xiphos.QROM.walshSign_add_left
assert_axioms Xiphos.QROM.sum_walshSign_eq
assert_axioms Xiphos.QROM.wht_selfAdjoint
assert_axioms Xiphos.QROM.wht_involutive
assert_axioms Xiphos.QROM.wht_isUnitary
assert_axioms Xiphos.QROM.wht_xor_shift
assert_axioms Xiphos.QROM.wht_zero_eq_uniform
assert_axioms Xiphos.QROM.wht_uniform_eq_zero
assert_axioms Xiphos.QROM.stdDecompLocal_selfAdjoint
assert_axioms Xiphos.QROM.stdDecompLocal_involutive
assert_axioms Xiphos.QROM.stdDecompLocal_isUnitary
assert_axioms Xiphos.QROM.compOLocal_isUnitary
assert_axioms Xiphos.QROM.compOLocal_involutive
assert_axioms Xiphos.QROM.compO_isUnitary
assert_axioms Xiphos.QROM.decompAll_isUnitary
assert_axioms Xiphos.QROM.decompAllLift_isUnitary
assert_axioms Xiphos.QROM.decompAllLift_compO
assert_axioms Xiphos.QROM.compressed_oracle_equiv_uniform
assert_axioms Xiphos.QROM.compressed_db_size_le_queries
assert_axioms Xiphos.QROM.commutator_collision_bound
assert_computable Xiphos.QROM.bitVecEquivFin
assert_computable Xiphos.QROM.bitVecXorEquiv
assert_computable Xiphos.QROM.bitInner +choice
assert_computable Xiphos.QROM.emptyDB
assert_computable Xiphos.QROM.dbSize +choice
assert_computable Xiphos.QROM.dbMerge
assert_computable Xiphos.QROM.dbSplitEquiv

-- QROM FailingGracefully, XiphosQROM PMF Bridges & Capstones Helpers
assert_axioms Xiphos.QROM.qrom_fo_extract_disturbance_error_bound
assert_axioms Xiphos.QROM.qrom_hct_collision_prob_le
assert_axioms Xiphos.QROM.qrom_hpk_collision_prob_le
assert_axioms Xiphos.QROM.MFfpNgWitness.isEmpty_of_perfect_correctness
assert_axioms Xiphos.QROM.legacyFixedKeyFfpAdvantage_eq_zero_of_correct
assert_axioms Xiphos.QROM.legacyFixedKeyFfpAdvantage_eq_one_of_always_failing
assert_axioms Xiphos.QROM.mFfpNgStopProbAt_prod_eq
assert_axioms Xiphos.QROM.mFfpNgStopProbAt_prod_le
assert_axioms Xiphos.QROM.mFfpNgGameIndProb_prod_le
assert_axioms Xiphos.QROM.sum_ffp_le_ng_add_δInd
assert_axioms Xiphos.QROM.recorded_hybrid_le_mFfpNg_δInd
assert_axioms Xiphos.QROM.canonical_mFfpNg_no_cliff_of_mul_lt
assert_axioms Xiphos.QROM.foEncRel_fiber_card_le
assert_axioms Xiphos.QROM.pmfDist_toReal_eq_abs
assert_axioms Xiphos.QROM.unlinkGuessGame_toReal_le
assert_axioms Xiphos.QROM.Capstones.gamma_le_m_of_nonempty
assert_axioms Xiphos.QROM.Capstones.gamma_le_256_of_isGammaSpread
assert_computable Xiphos.QROM.legacyFixedKeyFfpOutputProj +choice
assert_computable Xiphos.QROM.findDbCandidate? +choice
assert_computable Xiphos.QROM.simDecapU12FromDB +choice

-- Kopis Discrete Chernoff/MGF CBD DFR Supporting Lemmas (Xiphos/Kopis/DFR.lean)
assert_axioms Xiphos.Kopis.markov_prob_le
assert_axioms Xiphos.Kopis.chernoff_mgf_upper_prob_le
assert_axioms Xiphos.Kopis.chernoff_mgf_lower_prob_le
assert_axioms Xiphos.Kopis.chernoff_mgf_two_sided_prob_le
assert_axioms Xiphos.Kopis.chernoff_mgf_sum_add_upper_prob_le
assert_axioms Xiphos.Kopis.chernoff_mgf_sum_add_lower_prob_le
assert_axioms Xiphos.Kopis.chernoff_zpow_sum_add_upper_prob_le
assert_axioms Xiphos.Kopis.chernoff_zpow_sum_add_lower_prob_le
assert_axioms Xiphos.Kopis.chernoff_zpow_sum_add_asymm_prob_le
assert_axioms Xiphos.Kopis.kopis_single_coeff_chernoff_prob_le
assert_axioms Xiphos.Kopis.kopis768_single_coeff_dfr_error_bound
assert_axioms Xiphos.Kopis.kopis1024_single_coeff_dfr_error_bound
assert_axioms Xiphos.Kopis.kopis_pke_decrypt_fail_prob_le_of_noise_model
assert_axioms Xiphos.Kopis.kopis768_pke_decrypt_fail_prob_le_of_noise_model
assert_axioms Xiphos.Kopis.kopis1024_pke_decrypt_fail_prob_le_of_noise_model
assert_axioms Xiphos.Kopis.real_exp_le_taylor_of_abs_le_one
assert_axioms Xiphos.Kopis.compressToRpErr_eq_roundErrRpVal
assert_axioms Xiphos.Kopis.compressToRTErr_eq_roundErrRtVal
assert_axioms Xiphos.Kopis.prodTerm_mgf_neg
assert_axioms Xiphos.Kopis.pkeDecrypt_eq_of_not_kopisNoiseQExceeds
assert_axioms Xiphos.Kopis.pmfExpect_prodTerm_zpow_eq
assert_axioms Xiphos.Kopis.pmfExpect_roundErrRt_zpow_le
assert_axioms Xiphos.Kopis.pmfExpect_roundErrRt_neg_zpow_le
assert_computable Xiphos.Kopis.roundErrRpVal
assert_computable Xiphos.Kopis.roundErrRtVal
assert_computable Xiphos.Kopis.prodTermVal
assert_computable Xiphos.Kopis.kopisInnerTerms
assert_computable Xiphos.Kopis.kopisCoeffNoiseQ +choice
assert_computable Xiphos.Kopis.prodTermRatMGF +choice

-- Interactive 7-Oracle QROM Lifting Supporting Lemmas & Definitions
assert_axioms Xiphos.QROM.multi_o2h_lift_prob_le
assert_axioms Xiphos.QROM.multi_semiclassical_o2h_lift_prob_le
assert_axioms Xiphos.QROM.multi_hidden_fiber_lift_prob_le
assert_axioms Xiphos.QROM.multi_hidden_fiber_avg_lift_prob_le
assert_axioms Xiphos.QROM.multi_hidden_prefix_lift_prob_le
assert_axioms Xiphos.QROM.multi_comp_collision_lift_prob_le
assert_axioms Xiphos.QROM.multi_comp_noColl_proj_prob_le
assert_axioms Xiphos.QROM.multi_comp_dbRel_hit_lift_prob_le
assert_axioms Xiphos.QROM.multi_comp_extract_lift_prob_le
assert_axioms Xiphos.QROM.multi_round_hybrid_telescope_prob_le
assert_axioms Xiphos.QROM.multi_round_disagree_prob_le
assert_axioms Xiphos.QROM.multi_round_bad_event_prob_le
assert_axioms Xiphos.QROM.multi_round_uniform_bound_prob_le
assert_axioms Xiphos.QROM.interactiveProb_nonneg
assert_axioms Xiphos.QROM.interactiveProb_le_one
assert_axioms Xiphos.QROM.measProb_purified_eq_interactiveProb
assert_axioms Xiphos.QROM.measProb_projectToSingleOracle_eq_interactiveProb
assert_axioms Xiphos.QROM.measProb_projectToTwoOracles_eq_interactiveProb
assert_axioms Xiphos.QROM.multi_comp_equiv_uniform
assert_computable Xiphos.QROM.dropOracle
assert_computable Xiphos.QROM.mergeTables
assert_computable Xiphos.QROM.tablesSplitEquiv
assert_computable Xiphos.QROM.splitRegEquiv
assert_computable Xiphos.QROM.realizeTranscript
assert_computable Xiphos.QROM.hybridClassicalOracle
assert_computable Xiphos.QROM.u12OutcomeEquiv
assert_computable Xiphos.QROM.multiXorOracle +choice
assert_computable Xiphos.QROM.totalQueryCount +choice
assert_computable Xiphos.QROM.runBlockOp +choice
assert_computable Xiphos.QROM.branchStateAux +choice
assert_computable Xiphos.QROM.runInteractiveQAlg +choice
assert_computable Xiphos.QROM.recordQueryUnitary +choice
assert_computable Xiphos.QROM.ctrlBlockUnitary +choice
assert_computable Xiphos.QROM.purifiedOutProj +choice
assert_computable Xiphos.QROM.purifiedFinalState +choice
assert_computable Xiphos.QROM.foldUnitaries +choice
assert_computable Xiphos.QROM.projectToSingleOracle +choice
assert_computable Xiphos.QROM.projectOutProj +choice
assert_computable Xiphos.QROM.projectToTwoOracles +choice
assert_computable Xiphos.QROM.projectTwoOutProj +choice
assert_computable Xiphos.QROM.projectSuffixSteps +choice
assert_computable Xiphos.QROM.decapQueryEquiv +choice
assert_computable Xiphos.QROM.XiphosOracleCodec.toTables +choice
assert_computable Xiphos.QROM.InteractiveXiphosQAdv.qRO +choice
assert_computable Xiphos.QROM.InteractiveXiphosQAdv.toInteractiveQAlg +choice
assert_computable Xiphos.QROM.InteractiveUnlinkQAdv.toInteractiveQAlg +choice
assert_computable Xiphos.QROM.InteractiveUnlinkEnv.oracle1 +choice
assert_computable Xiphos.QROM.InteractiveUnlinkEnv.oracle01 +choice

-- Honest Experiment, Partial Decompression, Local Extraction & Failure Reduction Hops
assert_axioms Xiphos.QROM.avg_programAt_eq_avg_conditioned
assert_axioms Xiphos.QROM.avg_programAt_joint_eq_avg
assert_axioms Xiphos.QROM.HonestSample.pubKeys_hpub
assert_axioms Xiphos.QROM.honestRealDecapOracle_eq_honestDecapOracle
assert_axioms Xiphos.QROM.honest_game0_to_gameMid_prob_le
assert_axioms Xiphos.QROM.honest_gameMid_to_game1_prob_le
assert_axioms Xiphos.QROM.honest_game01_hop_prob_le
assert_axioms Xiphos.QROM.honest_game1_to_noColl_prob_le
assert_axioms Xiphos.QROM.programmed_compO_preserves_empty
assert_axioms Xiphos.QROM.decompExceptLift_progCompO
assert_axioms Xiphos.QROM.compRecordMixedRespUnitary_single_coord
assert_axioms Xiphos.QROM.mixed_live_preserves_empty
assert_axioms Xiphos.QROM.mixed_live_equiv_uniform_conditioned
assert_axioms Xiphos.QROM.mixed_live_equiv_uniform
assert_axioms Xiphos.QROM.honest_mixed_live_preserves_empty
assert_axioms Xiphos.QROM.honest_mixed_live_equiv_uniform
assert_axioms Xiphos.QROM.avg_honest_mixed_live_eq_probHonestGame1
assert_axioms Xiphos.QROM.norm_comm_stdDecompLocal_subsetProj_le
assert_axioms Xiphos.QROM.norm_comm_decompAtDB_subsetProjAtDB_le
assert_axioms Xiphos.QROM.norm_real_vs_diag_db_le
assert_axioms Xiphos.QROM.abs_measProb_real_vs_diag_db_le
assert_axioms Xiphos.QROM.abs_measProb_real_vs_diag_db_of_spread_le
assert_axioms Xiphos.QROM.decompAll_conj_singleCoord_eq_decompAtDB
assert_axioms Xiphos.QROM.firstCandidate_sound
assert_axioms Xiphos.QROM.firstCandidate_isSome_iff
assert_axioms Xiphos.QROM.firstCandidate_twoValued_fiber
assert_axioms Xiphos.QROM.norm_comm_candRecordOp_compO_le
assert_axioms Xiphos.QROM.norm_comm_firstCandidate_record_compO_le
assert_axioms Xiphos.QROM.live_suffix_candidate_disturb_le
assert_axioms Xiphos.QROM.abs_measProb_hybridDiag_le
assert_axioms Xiphos.QROM.abs_measProb_hybridRecord_le
assert_axioms Xiphos.QROM.abs_measProb_extract_hybrid_le
assert_axioms Xiphos.QROM.abs_measProb_extract_hybrid_spread_le
assert_axioms Xiphos.QROM.extract_bound_le_gammaSpreadError
-- Subset-Masked Resampling Triangle Helpers (Xiphos/QROM/Resampling.lean)
assert_axioms Xiphos.QROM.absDiff_sum_ite_triangle_le
assert_axioms Xiphos.QROM.absDiff_tsum_ite_triangle_le
assert_axioms Xiphos.QROM.absDiff_sum_ite_mask_le
assert_axioms Xiphos.QROM.absDiff_tsum_ite_mask_le
assert_axioms Xiphos.QROM.pmf_absDiff_ite_triangle_le
assert_axioms Xiphos.QROM.pmf_absDiff_ite_mask_le
assert_axioms Xiphos.QROM.ennAbsDiff_self
assert_axioms Xiphos.QROM.ennAbsDiff_symm
assert_axioms Xiphos.QROM.ennAbsDiff_zero_left
assert_axioms Xiphos.QROM.ennAbsDiff_le_one
assert_axioms Xiphos.QROM.ennAbsDiff_eq_ofReal_abs
assert_axioms Xiphos.QROM.abs_pmf_tsum_sub_mask_of_good_le
assert_axioms Xiphos.QROM.pmf_bind_absDiff_ite_triangle_le
assert_axioms Xiphos.QROM.abs_pmf_tsum_sub_ite_triangle_le
assert_axioms Xiphos.QROM.abs_pmf_tsum_sub_ite_mask_le
assert_axioms Xiphos.QROM.abs_pmf_tsum_sub_of_goodCoins_le
assert_axioms Xiphos.QROM.absDiff_resample_coord_le
assert_axioms Xiphos.QROM.abs_pmf_resample_coord_le
assert_axioms Xiphos.QROM.resampling_fin2_tight_example
-- Zhandry 2q-Wise Polynomial Oracle Simulation & P2 Good-Coins Reserve (Xiphos/QROM/PolyOracle.lean)
assert_axioms Xiphos.QROM.kWiseUniform_iff_inj
assert_axioms Xiphos.QROM.kWiseUniform_expect_real_eq
assert_axioms Xiphos.QROM.kWiseUniform_expect_tsum_eq
assert_axioms Xiphos.QROM.IsIndPoly.add
assert_axioms Xiphos.QROM.permFamilyOracle_apply
assert_axioms Xiphos.QROM.uniform_kWiseUniform
assert_axioms Xiphos.QROM.precomp_injective_kWiseUniform
assert_axioms Xiphos.QROM.truncate_kWiseUniform
assert_axioms Xiphos.QROM.polyOraclePMF_kWiseUniform
assert_axioms Xiphos.QROM.galoisFieldToBitVec_isRegularMap
assert_axioms Xiphos.QROM.bitVecPolyOraclePMF_kWiseUniform
assert_axioms Xiphos.QROM.exists_bitVec_kWiseUniform_of_card_le
assert_axioms Xiphos.QROM.simPerfect_permFamily_of_kWiseUniform
assert_axioms Xiphos.QROM.simPerfect_of_kWiseUniform
assert_axioms Xiphos.QROM.simPerfect_xorOracle_of_kWiseUniform
assert_axioms Xiphos.QROM.simPerfect_single_in_multi_of_kWiseUniform
assert_axioms Xiphos.QROM.simPerfect_multi_subset_of_kWiseUniform
assert_axioms Xiphos.QROM.simPerfect_multi_of_kWiseUniform
assert_axioms Xiphos.QROM.simPerfect_xiphos_single_of_kWiseUniform
assert_axioms Xiphos.QROM.simPerfect_xiphos_multi_of_kWiseUniform
assert_axioms Xiphos.QROM.simPerfect_with_classical_service_of_kWiseUniform
assert_axioms Xiphos.QROM.simPerfect_with_classical_service_rounds_of_kWiseUniform
assert_axioms Xiphos.QROM.poly_step_bound_of_bounded
assert_axioms Xiphos.QROM.goodCoins_distinguish_prob_le
assert_axioms Xiphos.QROM.goodCoins_poly_bound_prob_le
assert_axioms Xiphos.QROM.goodCoins_bitVec_poly_bound_prob_le
assert_axioms Xiphos.QROM.linear_recorded_round_diff_le
assert_axioms Xiphos.QROM.RecordedHybridChain.hybrid_step_recorded_prob_le
assert_axioms Xiphos.QROM.RecordedHybridChain.hybrid_telescope_nat_prob_le
assert_axioms Xiphos.QROM.RecordedHybridChain.hybrid_telescope_recorded_prob_le
assert_axioms Xiphos.QROM.ffp_stop_adv_corr_eq
assert_axioms Xiphos.QROM.ffp_corr_le_dist_adv_add_ind
assert_axioms Xiphos.QROM.ffp_corr_le_ng_add_ind
assert_axioms Xiphos.QROM.sum_ffp_le_dist_adv_add_ind
assert_axioms Xiphos.QROM.sum_ffp_le_ng_add_ind
assert_axioms Xiphos.QROM.recorded_hybrid_le_mFfpNg_add_ind
assert_axioms Xiphos.QROM.recorded_hybrid_le_mFfpNg_indBound
assert_axioms Xiphos.QROM.dbRel_hit_interleaved_prob_le
assert_axioms Xiphos.QROM.dbRel_hit_interleaved_min_prob_le
assert_axioms Xiphos.QROM.dbRel_hit_interleaved_density_prob_le
assert_axioms Xiphos.QROM.ind_dbRel_hit_tail_prob_le
assert_axioms Xiphos.QROM.ind_dbRel_hit_tail_dual_prob_le
assert_axioms Xiphos.QROM.ind_dbRel_split_per_input_tail_prob_le
assert_axioms Xiphos.QROM.ind_mFfpNg_tail_prob_le
assert_axioms Xiphos.QROM.recorded_hybrid_le_mFfpNg_tail

-- Unpublished Diversifiers, PubKey Collisions, Challenge INT-CTXT & Live Game Hops
assert_axioms Xiphos.QROM.pubKeySeed_collision_prob_le
assert_axioms Xiphos.QROM.pubKeyHash_collision_prob_le
assert_axioms Xiphos.QROM.pubKeyHash_collision_codec_prob_le
assert_axioms Xiphos.QROM.pubKeyHash_collision_derived_prob_le
assert_axioms Xiphos.QROM.firstCandidate_twoValued_fiber_of_noColl
assert_axioms Xiphos.QROM.avg_hPk_trunc_noColl_diff_le
assert_axioms Xiphos.QROM.unpub_hdiv_prefix_hit_prob_le
assert_axioms Xiphos.QROM.unpub_hpk_seed_fiber_prob_le
assert_axioms Xiphos.QROM.unpub_single_rho_pub_collision_prob_le
assert_axioms Xiphos.QROM.unpub_rho_pub_collision_prob_le
assert_axioms Xiphos.QROM.unpub_pkh_pub_collision_prob_le
assert_axioms Xiphos.QROM.unpub_reencrypt_spread_prob_le
assert_axioms Xiphos.QROM.unpub_reencrypt_o2h_prob_le
assert_axioms Xiphos.QROM.unpub_div_total_prob_le
assert_axioms Xiphos.QROM.sandwich_prob_diff_le
assert_axioms Xiphos.QROM.transcript_sandwich_prob_diff_le
assert_axioms Xiphos.QROM.interactiveProb_sub_guarded_le_transcriptHitProb
assert_axioms Xiphos.QROM.qromIntCtxtAdversary_win_prob_eq
assert_axioms Xiphos.QROM.same_epk_guard_prob_le
assert_axioms Xiphos.QROM.same_epk_guard_sampled_prob_le
assert_axioms Xiphos.QROM.kdf_hidden_fiber_prob_le
assert_axioms Xiphos.QROM.kdf_hidden_fiber_sampled_prob_le
assert_axioms Xiphos.QROM.diff_epk_guard_prob_le
assert_axioms Xiphos.QROM.diff_epk_guard_sampled_prob_le
assert_axioms Xiphos.QROM.challenge_guard_prob_le
-- Conditional Live Interactive QROM IND-CCA2 + U-12 Sub-Reductions & Arithmetic Checks
-- (moved out of Tier 1 headline in Wave 10; explicit pins for non-marker renamed theorems)
assert_axioms Xiphos.QROM.canonicalMFfpNgGameOfCfg
assert_axioms Xiphos.QROM.canonicalMFfpNgGameOfCfg_alg
assert_axioms Xiphos.QROM.canonicalMFfpNgGameOfCfg_keyDist_w
assert_axioms Xiphos.QROM.LiveHop12Witness.ffpGame
assert_axioms Xiphos.QROM.honest_live_qrom_ind_cca2_u12_prob_le
assert_axioms Xiphos.QROM.honest_live_qrom_zero_rounds_eq
assert_axioms Xiphos.QROM.honest_live_qrom_perfect_correctness_zero
assert_axioms Xiphos.QROM.honest_live_qrom_honest_enc_accepts_one
assert_axioms Xiphos.QROM.canonical_mFfpNg_kopis_no_cliff
assert_axioms Xiphos.QROM.Capstones.xiphos768_live_qrom_ind_cca2_u12_conditional_of_hop12
assert_axioms Xiphos.QROM.Capstones.xiphos1024_live_qrom_ind_cca2_u12_conditional_of_hop12
assert_axioms Xiphos.QROM.Capstones.xiphos768_hhm22_vs_hhk17_conditional_arith
assert_axioms Xiphos.QROM.Capstones.xiphos768_qrom_stat_overhead_arith
assert_axioms Xiphos.QROM.Capstones.xiphos1024_qrom_stat_overhead_arith
assert_axioms Xiphos.QROM.live_hop1_extract_hybrid_prob_le
assert_axioms Xiphos.QROM.live_hop12_conditional_prob_le
assert_axioms Xiphos.QROM.honest_game2_to_noColl_prob_le
assert_axioms Xiphos.QROM.diff_epk_guard_real_kdf_sampled_prob_le
assert_axioms Xiphos.QROM.same_epk_guard_sampled_masked_prob_le
assert_axioms Xiphos.QROM.live_game225_to_game25_ow_le
assert_axioms Xiphos.QROM.liveOwStepBound_le_owCpa_sqrt
assert_axioms Xiphos.QROM.live_game25_to_game275_prob_le
assert_axioms Xiphos.QROM.live_game275_to_game3_prob_le
assert_axioms Xiphos.QROM.live_hop3_genSecret_prob_le
assert_axioms Xiphos.QROM.live_hop34_mlwr_prob_le
assert_axioms Xiphos.QROM.live_game4_aead_indCpa_prob_eq
assert_axioms Xiphos.QROM.ffp_and_ow_secret_free_check
assert_axioms Xiphos.QROM.legacy_liveHop12_kdf_mismatch_unsat
assert_axioms Xiphos.QROM.legacy_liveHop12_coll_drop_unsat
assert_axioms Xiphos.QROM.legacy_liveHop12_c2_gap_unsat
assert_axioms Xiphos.QROM.legacy_liveHop12_c2_gap_hyps_sat
assert_axioms Xiphos.QROM.colliding_pke_simCandSsSet_ge_two
-- Implicit H_q(ct) Multi-Key Xiphos QROM Redesign (Xiphos/QROM/ImplicitHq.lean; Tier 2)
-- Eliminates liveSimOracleFull, hMsgComplete, hMatchCap, εTable13, εTable32, and LiveHop12Witness.
assert_axioms Xiphos.QROM.firstGoodPublishedIdx_spec
assert_axioms Xiphos.QROM.firstGoodPublishedIdx_isSome_of_exists
assert_axioms Xiphos.QROM.hSsSlot_injective
assert_axioms Xiphos.QROM.hSsOfQ_uniform_eq
assert_axioms Xiphos.QROM.avg_hSsOfQ_eq
assert_axioms Xiphos.QROM.findPublishedDivIdx_eq_some_iff
assert_axioms Xiphos.QROM.findPublishedDivIdx_eq_none_iff
assert_axioms Xiphos.QROM.implicitHqRecordedOracle_challenge
assert_axioms Xiphos.QROM.implicitHqRecordedOracle_eq_validHq_of_good
assert_axioms Xiphos.QROM.norm_sq_subsetProj_stdDecompLocal_none
assert_axioms Xiphos.QROM.norm_sq_subsetProjAtDB_decompAllOnDB_le
assert_axioms Xiphos.QROM.norm_sq_eq_pair_decompLocal2_le
assert_axioms Xiphos.QROM.norm_sq_eq_pair_decompAllOnDB_le
assert_axioms Xiphos.QROM.avg_norm_sq_isSome_coord_le
assert_axioms Xiphos.QROM.avg_norm_sq_isSome_coord_except_le
assert_axioms Xiphos.QROM.avg_programFiber_eq
assert_axioms Xiphos.QROM.multi_hidden_fiber_event_prob_le
assert_axioms Xiphos.QROM.impl_game0_to_game1a_prob_le
assert_axioms Xiphos.QROM.impl_game1a_to_game1b_prob_le
assert_axioms Xiphos.QROM.impl_game1b_to_game1c_eq
assert_axioms Xiphos.QROM.impl_game1c_to_game1d_prob_le
assert_axioms Xiphos.QROM.badFoEntry_card_div_le
assert_axioms Xiphos.QROM.impl_game1d_to_game1e_prob_le
assert_axioms Xiphos.QROM.mixedStateAtAux2_norm
assert_axioms Xiphos.QROM.impl_game1e_to_noXStar_prob_le
assert_axioms Xiphos.QROM.implRecUnitary_isUnitary
assert_axioms Xiphos.QROM.implCompHssStepOpt_isUnitary
assert_axioms Xiphos.QROM.norm_mixedInitState_ihq
assert_axioms Xiphos.QROM.schedMatchingPos_length
assert_axioms Xiphos.QROM.mixedStateBeforePos_norm
assert_axioms Xiphos.QROM.schedMatchingPos_foSs_length
assert_axioms Xiphos.QROM.implCompOutProj_isProj
assert_axioms Xiphos.QROM.probImplG3_eq_game3Gen
assert_axioms Xiphos.QROM.impl_hop3_genSecret_prob_le
assert_axioms Xiphos.QROM.impl_hop34_mlwr_prob_le
assert_axioms Xiphos.QROM.impl_game4_aead_indCpa_prob_eq
assert_axioms Xiphos.QROM.honest_implicit_hq_ind_cca2_u12_prob_le
assert_axioms Xiphos.QROM.honest_implicit_hq_qD1_hyps_sat
assert_axioms Xiphos.QROM.honest_implicit_hq_goodCoins_ind_cca2_u12_prob_le
assert_axioms Xiphos.QROM.honest_implicit_hq_goodCoins_qD1_hyps_sat
-- Zhandry 2q-Wise Polynomial Simulation & CollWeight Bridges for ImplicitHq (Xiphos/QROM/ImplicitHqPoly.lean; Tier 2)
assert_axioms Xiphos.QROM.HasIndPolyStep.mono
assert_axioms Xiphos.QROM.isIndPoly_g3_hDiv
assert_axioms Xiphos.QROM.isIndPoly_g3_hFb
assert_axioms Xiphos.QROM.isIndPoly_g3_hSs
assert_axioms Xiphos.QROM.isIndPoly_g3_hKdf
assert_axioms Xiphos.QROM.isIndPoly_g3_hQ
assert_axioms Xiphos.QROM.isIndPoly_g3_hCt
assert_axioms Xiphos.QROM.implSampleRunPoly_eq
assert_axioms Xiphos.QROM.probImplG3_poly_eq
assert_axioms Xiphos.QROM.probImplG3_eq_poly_expect
assert_axioms Xiphos.QROM.implGame34KeysDistPoly_eq
assert_axioms Xiphos.QROM.implGame34CtDistPoly_eq
assert_axioms Xiphos.QROM.implAeadIndCpaAdvPoly_game_eq
assert_axioms Xiphos.QROM.probImplG3_bitVecPolyOracle_eq
assert_axioms Xiphos.QROM.abs_pmf_tsum_sub_ite_mask_collWeight_le
assert_axioms Xiphos.QROM.kopis768_resampling_collWeight_error_bound
assert_axioms Xiphos.QROM.kopis1024_resampling_collWeight_error_bound

-- Stage-1 Constant-Time Leakage Supporting Lemmas & Adapters (Xiphos/Leakage/*.lean)
assert_computable Xiphos.Leakage.symDecryptSelectMasked
assert_computable Xiphos.Leakage.symDecryptSelect
assert_computable Xiphos.Leakage.symDecryptBranching
assert_computable Xiphos.Leakage.stripLeakAdv +choice
assert_computable Xiphos.Leakage.stripUnifiedLeakAdv +choice
assert_computable Xiphos.Leakage.compileCcaLeakGame0 +choice
assert_computable Xiphos.Leakage.enrichTranscript
assert_computable Xiphos.Leakage.stripLeakInteractiveQAdv +choice
assert_computable Xiphos.Leakage.stage1U12BranchingCT
assert_axioms Xiphos.Leakage.IsCT.bind
assert_axioms Xiphos.Leakage.IsCT.fixedLoop
assert_axioms Xiphos.Leakage.not_isCT_of_branch_diff
assert_axioms Xiphos.Leakage.isCT_pure_accepts_secret_branch
assert_axioms Xiphos.Leakage.vacuous_empty_contracts_leak_nil
assert_axioms Xiphos.Leakage.publicStage1Trace_length_ge_14
assert_axioms Xiphos.Leakage.publicStage1Trace_noBranch
assert_computable Xiphos.Leakage.AeadCTBundle.ofPoly1305Bytes
assert_axioms Xiphos.Leakage.sym_decrypt_select_isCT
assert_axioms Xiphos.Leakage.sym_decrypt_select_masked_isCT
assert_axioms Xiphos.Leakage.sym_decrypt_select_val_eq_branching
assert_axioms Xiphos.Leakage.branching_aead_not_isCT
assert_axioms Xiphos.Leakage.stage1_u12_core_isCT
assert_axioms Xiphos.Leakage.stage1_u12_isCT
assert_axioms Xiphos.Leakage.stage1U12CT_val_eq
assert_axioms Xiphos.Leakage.polyMulCoeffCT_fst
assert_axioms Xiphos.Leakage.polyMulCT_isCT
assert_axioms Xiphos.Leakage.vecDotCT_fst
assert_axioms Xiphos.Leakage.matVecMulCT_fst
assert_axioms Xiphos.Leakage.kopisDerivePkCT_fst
assert_axioms Xiphos.Leakage.kopisDerivePkCT_ct
assert_axioms Xiphos.Leakage.kopisPkeEncryptCT_fst
assert_axioms Xiphos.Leakage.kopisPkeEncryptCT_ct
assert_axioms Xiphos.Leakage.kopisPkeDecryptCT_fst
assert_axioms Xiphos.Leakage.kopisPkeDecryptCT_ct
assert_axioms Xiphos.Leakage.kopis_stage1_u12_val_eq
assert_axioms Xiphos.Leakage.kopis_stage1_u12_isCT
assert_axioms Xiphos.Leakage.kopis768_stage1_u12_isCT
assert_axioms Xiphos.Leakage.kopis1024_stage1_u12_isCT
assert_axioms Xiphos.Leakage.stripLeakAdv_queryBound
assert_axioms Xiphos.Leakage.interactiveProbLeak_eq_strip
assert_axioms Xiphos.Leakage.leakage_augmented_implicit_hq_ind_cca2_u12_prob_le
assert_axioms Xiphos.Leakage.leakage_augmented_implicit_hq_goodCoins_ind_cca2_u12_prob_le
-- Single-file Audit Entrypoint Aliases for Wave 11 (Xiphos/TrustedDefs.lean; Tier 2)
assert_axioms Xiphos.TrustedDefs.honest_implicit_hq_ind_cca2_u12_prob_le
assert_axioms Xiphos.TrustedDefs.honest_implicit_hq_goodCoins_ind_cca2_u12_prob_le
assert_axioms Xiphos.TrustedDefs.probImplG3_bitVecPolyOracle_eq
assert_axioms Xiphos.TrustedDefs.leakage_augmented_implicit_hq_ind_cca2_u12_prob_le
assert_axioms Xiphos.TrustedDefs.leakage_augmented_implicit_hq_goodCoins_ind_cca2_u12_prob_le

-- ============================================================================
-- Wave 12 Gap-Closing Bridges, Tightened Bounds & All-7-Oracle *Poly
-- (Tier 2 section; includes computable defs pinned assert_computable +choice)
-- ============================================================================

-- Newly public ImplicitHq.lean helpers (private removed in Wave 12; zero logic changes)
assert_axioms Xiphos.QROM.nonCtStarInfo
assert_axioms Xiphos.QROM.decapCoordOpt
assert_axioms Xiphos.QROM.decapRespReal
assert_axioms Xiphos.QROM.decapRespDiag
assert_axioms Xiphos.QROM.implDecapRealOp
assert_axioms Xiphos.QROM.implCompRealState
assert_axioms Xiphos.QROM.implCompDiagState
assert_axioms Xiphos.QROM.implCompRecState
assert_axioms Xiphos.QROM.probImplCompReal
assert_axioms Xiphos.QROM.probImplCompDiag
assert_axioms Xiphos.QROM.probImplCompRecorded
assert_axioms Xiphos.QROM.probImplG2b
assert_axioms Xiphos.QROM.probImplG2dClean
assert_axioms Xiphos.QROM.probImplG1eNoXStar_eq_compReal
assert_axioms Xiphos.QROM.impl_compReal_to_compDiag_prob_le
assert_axioms Xiphos.QROM.impl_compRecorded_to_game2b_ow_le
assert_axioms Xiphos.QROM.impl_game2b_to_game2d_prob_le
assert_axioms Xiphos.QROM.impl_game2d_to_game3_intCtxt_le

-- P0 DFR Bridge (Xiphos/Kopis/DFRBridge.lean; Fourier/Bahadur-Rao + msg independence + max-key sharpness)
assert_axioms Xiphos.Kopis.bahadur_rao_zpow_sum_add_asymm_prob_le
assert_axioms Xiphos.Kopis.kopis_single_coeff_bahadur_rao_prob_le
assert_axioms Xiphos.Kopis.kopis768_single_coeff_dfr_tight_bound
assert_axioms Xiphos.Kopis.kopis1024_single_coeff_dfr_tight_bound
assert_axioms Xiphos.Kopis.kopis768_cbd_dfr_tight_bound
assert_axioms Xiphos.Kopis.kopis1024_cbd_dfr_tight_bound
assert_axioms Xiphos.Kopis.kopis768_pke_decrypt_fail_prob_le_of_independence_tight
assert_axioms Xiphos.Kopis.kopis1024_pke_decrypt_fail_prob_le_of_independence_tight
assert_axioms Xiphos.Kopis.pkeDecrypt_pkeEncrypt_eq_iff_zero_msg
assert_axioms Xiphos.Kopis.kopis_pkeKeyDfr_eq_zero_msg
assert_axioms Xiphos.Kopis.unifiedRom_hDFR_of_key_marginal
assert_axioms Xiphos.Kopis.publishedKeyDfrBound_of_key_marginal
assert_axioms Xiphos.Kopis.kopis768_pke_multi_key_all_msg_union_bound_tight
assert_axioms Xiphos.Kopis.kopis1024_pke_multi_key_all_msg_union_bound_tight
assert_axioms Xiphos.Kopis.max_key_expect_sharp_counterexample
assert_axioms Xiphos.Kopis.kopis768_publishedKeyDfrBound_of_independence
assert_axioms Xiphos.Kopis.kopis1024_publishedKeyDfrBound_of_independence
assert_axioms Xiphos.Kopis.kopis768_dfr_bridge_rom_arith
assert_axioms Xiphos.Kopis.kopis1024_dfr_bridge_rom_arith
assert_axioms Xiphos.Kopis.kopis768_dfr_bridge_qrom_goodCoins_arith
assert_axioms Xiphos.Kopis.kopis1024_dfr_bridge_qrom_goodCoins_arith
assert_axioms Xiphos.Kopis.KopisCoeffTailBound
assert_axioms Xiphos.Kopis.kopisCoeffTailBound_of_independence
assert_axioms Xiphos.Kopis.kopis768_coeffTailBound_of_independence
assert_axioms Xiphos.Kopis.kopis1024_coeffTailBound_of_independence
assert_axioms Xiphos.Kopis.kopis_pke_decrypt_fail_prob_le_of_tail_le
assert_axioms Xiphos.Kopis.kopis768_pke_decrypt_fail_prob_le_of_tail_le
assert_axioms Xiphos.Kopis.kopis1024_pke_decrypt_fail_prob_le_of_tail_le
assert_axioms Xiphos.Kopis.kopisCoeffTailBound_of_zero_msg
assert_axioms Xiphos.Kopis.pkeChallengeDfr_le_of_key_marginal
assert_axioms Xiphos.Kopis.kopis768_pkeChallengeDfr_le_of_tail_le
assert_axioms Xiphos.Kopis.kopis1024_pkeChallengeDfr_le_of_tail_le
assert_axioms Xiphos.Kopis.kopis768_pkeChallengeDfr_le_of_independence
assert_axioms Xiphos.Kopis.kopis1024_pkeChallengeDfr_le_of_independence
assert_axioms Xiphos.Kopis.kopis768_publishedKeyDfrBound_of_tail_le
assert_axioms Xiphos.Kopis.kopis1024_publishedKeyDfrBound_of_tail_le
assert_axioms Xiphos.Kopis.kopis768_unifiedRom_hDFR_of_tail_le
assert_axioms Xiphos.Kopis.kopis1024_unifiedRom_hDFR_of_tail_le
assert_axioms Xiphos.Kopis.kopis768_unifiedRom_hDFR_of_independence
assert_axioms Xiphos.Kopis.kopis1024_unifiedRom_hDFR_of_independence

-- P0 Spread Bridge (Xiphos/Kopis/SpreadBridge.lean; Markov on collWeight + A4 + QROM/ROM discharges)
assert_axioms Xiphos.Kopis.SpreadBridge.admissibleKopisPk
assert_axioms Xiphos.Kopis.SpreadBridge.vecBPrimeCollProb
assert_axioms Xiphos.Kopis.SpreadBridge.admissibleKopisMat
assert_axioms Xiphos.Kopis.SpreadBridge.kopisSpreadVecDist
assert_axioms Xiphos.Kopis.SpreadBridge.kopisSpreadEmbedDist
assert_axioms Xiphos.Kopis.SpreadBridge.kopisBadMatDist
assert_axioms Xiphos.Kopis.SpreadBridge.kopisBadMatMultiDist
assert_axioms Xiphos.Kopis.SpreadBridge.KopisQromWiring
assert_axioms Xiphos.Kopis.SpreadBridge.qromAdmissiblePk
assert_axioms Xiphos.Kopis.SpreadBridge.clampKopisPke
assert_axioms Xiphos.Kopis.SpreadBridge.clampKopisAlg
assert_axioms Xiphos.Kopis.SpreadBridge.clampKopisUnifiedConfig
assert_axioms Xiphos.Kopis.SpreadBridge.GoodDivLog
assert_axioms Xiphos.Kopis.SpreadBridge.not_admissibleKopisPk_zero
assert_axioms Xiphos.Kopis.SpreadBridge.kopis1024_not_admissibleKopisPk_id
assert_axioms Xiphos.Kopis.SpreadBridge.kopis768_badKey_prob_le_of_tau
assert_axioms Xiphos.Kopis.SpreadBridge.kopis1024_badKey_prob_le_of_tau
assert_axioms Xiphos.Kopis.SpreadBridge.kopis768_badKey_prob_le_tau512
assert_axioms Xiphos.Kopis.SpreadBridge.kopis1024_badKey_prob_le_tau512
assert_axioms Xiphos.Kopis.SpreadBridge.kopis768_avg_vecBPrimeCollProb_le
assert_axioms Xiphos.Kopis.SpreadBridge.kopis1024_avg_vecBPrimeCollProb_le
assert_axioms Xiphos.Kopis.SpreadBridge.kopis768_badMat_prob_le_of_tau
assert_axioms Xiphos.Kopis.SpreadBridge.kopis1024_badMat_prob_le_of_tau
assert_axioms Xiphos.Kopis.SpreadBridge.kopis768_badMat_prob_le_tau512
assert_axioms Xiphos.Kopis.SpreadBridge.kopis1024_badMat_prob_le_tau512
assert_axioms Xiphos.Kopis.SpreadBridge.kopis_uniform_mat_cbd_target_prob_le
assert_axioms Xiphos.Kopis.SpreadBridge.kopis768_uniform_mat_cbd_target_prob_le
assert_axioms Xiphos.Kopis.SpreadBridge.kopis1024_uniform_mat_cbd_target_prob_le
assert_axioms Xiphos.Kopis.SpreadBridge.kopis_castQP_target_prob_le
assert_axioms Xiphos.Kopis.SpreadBridge.kopis768_castQP_target_prob_le
assert_axioms Xiphos.Kopis.SpreadBridge.kopis1024_castQP_target_prob_le
assert_axioms Xiphos.Kopis.SpreadBridge.kopis_seeded_vecBPrime_prob_le
assert_axioms Xiphos.Kopis.SpreadBridge.kopis_badMat_genMat_prob_le
assert_axioms Xiphos.Kopis.SpreadBridge.kopis_badMat_multi_genMat_prob_le
assert_axioms Xiphos.Kopis.SpreadBridge.admissibleSeededKopisPk
assert_axioms Xiphos.Kopis.SpreadBridge.kopis_admissibleSeededKeySpreadA4_of_sampler
assert_axioms Xiphos.Kopis.SpreadBridge.kopis768_admissibleSeededKeySpreadA4_of_sampler
assert_axioms Xiphos.Kopis.SpreadBridge.kopis1024_admissibleSeededKeySpreadA4_of_sampler
assert_axioms Xiphos.Kopis.SpreadBridge.kopis768_admissibleSeededKeySpreadA4_242
assert_axioms Xiphos.Kopis.SpreadBridge.kopis1024_admissibleSeededKeySpreadA4_242
assert_axioms Xiphos.Kopis.SpreadBridge.scaledIdMat
assert_axioms Xiphos.Kopis.SpreadBridge.bitVec256ToSecretVec
assert_axioms Xiphos.Kopis.SpreadBridge.kopis_scaledIdMat_compress_eq
assert_axioms Xiphos.Kopis.SpreadBridge.kopis_scaledIdMat_admissible
assert_axioms Xiphos.Kopis.SpreadBridge.kopis_restricted_hSam_witness
assert_axioms Xiphos.Kopis.SpreadBridge.kopis768_restricted_hSam_witness_242
assert_axioms Xiphos.Kopis.SpreadBridge.kopis1024_restricted_hSam_witness_242
assert_axioms Xiphos.Kopis.SpreadBridge.kopis_unifiedCapTotal_clamp_le
assert_axioms Xiphos.Kopis.SpreadBridge.kopis768_unified_rom_spread_discharged_242
assert_axioms Xiphos.Kopis.SpreadBridge.kopis1024_unified_rom_spread_discharged_242
assert_axioms Xiphos.Kopis.SpreadBridge.kopis_spread_rom_arith_242
assert_axioms Xiphos.Kopis.SpreadBridge.kopis_publishedKeySpreadBound_of_sampler
assert_axioms Xiphos.Kopis.SpreadBridge.kopis_badPublishedKeyProb_le
assert_axioms Xiphos.Kopis.SpreadBridge.kopis_seedAvgUnpubSpreadBound_of_published
assert_axioms Xiphos.Kopis.SpreadBridge.kopis768_implicit_hq_spread_discharged_prob_le
assert_axioms Xiphos.Kopis.SpreadBridge.kopis1024_implicit_hq_spread_discharged_prob_le
assert_axioms Xiphos.Kopis.SpreadBridge.kopis768_implicit_hq_goodCoins_spread_discharged_prob_le
assert_axioms Xiphos.Kopis.SpreadBridge.kopis1024_implicit_hq_goodCoins_spread_discharged_prob_le
assert_axioms Xiphos.Kopis.SpreadBridge.kopis_clamp_hSpread
assert_axioms Xiphos.Kopis.SpreadBridge.kopis_clamp_hDFR_le
assert_axioms Xiphos.Kopis.SpreadBridge.kopis_unifiedGame0Dist_clamp_le
assert_axioms Xiphos.Kopis.SpreadBridge.kopis768_unified_rom_spread_discharged
assert_axioms Xiphos.Kopis.SpreadBridge.kopis1024_unified_rom_spread_discharged
assert_axioms Xiphos.Kopis.SpreadBridge.kopis_spread_rom_arith

-- P1 q = 2^64 QROM Tightening (Xiphos/QROM/ImplicitHqTight.lean)
assert_axioms Xiphos.QROM.norm_decompList_firstMatch_sub_le
assert_axioms Xiphos.QROM.norm_ctHssCompOp_sub_clean_le
assert_axioms Xiphos.QROM.impl_game1c_to_game1d_tight_prob_le
assert_axioms Xiphos.QROM.impl_compDiag_to_compRecorded_tight_prob_le
assert_axioms Xiphos.QROM.implicitHqTightPerBitBound
assert_axioms Xiphos.QROM.honest_implicit_hq_tight_ind_cca2_u12_prob_le
assert_axioms Xiphos.QROM.implicitHqGoodCoinsStatSubtotal
assert_axioms Xiphos.QROM.implicitHqTightStatSubtotal
assert_axioms Xiphos.QROM.xiphos768_implicit_hq_goodCoins_wave11_stat_arith
assert_axioms Xiphos.QROM.xiphos1024_implicit_hq_goodCoins_wave11_stat_arith
assert_axioms Xiphos.QROM.xiphos768_implicit_hq_tight_stat_arith
assert_axioms Xiphos.QROM.xiphos1024_implicit_hq_tight_stat_arith
assert_axioms Xiphos.QROM.xiphos768_implicit_hq_tight_munion_stat_arith
assert_axioms Xiphos.QROM.xiphos1024_implicit_hq_tight_munion_stat_arith
assert_axioms Xiphos.QROM.xiphos768_implicit_hq_tight_stat_arith_g242
assert_axioms Xiphos.QROM.xiphos1024_implicit_hq_tight_stat_arith_g242

-- Composed Kopis-768/1024 Tight QROM Capstones (Xiphos/QROM/KopisTight.lean)
assert_axioms Xiphos.QROM.kopis768_implicit_hq_tight_spread_dfr_discharged_prob_le
assert_axioms Xiphos.QROM.kopis1024_implicit_hq_tight_spread_dfr_discharged_prob_le

-- P1 All-7-Oracle *Poly Promotion & CollWeight Bridge (Xiphos/QROM/ImplicitHqPoly.lean)
assert_axioms Xiphos.QROM.implBind7TablesAllPoly
assert_axioms Xiphos.QROM.implSampleRunAllPoly
assert_axioms Xiphos.QROM.implOwCpaAdversaryAllPoly
assert_axioms Xiphos.QROM.implIntCtxtAdversaryAllPoly
assert_axioms Xiphos.QROM.implGame3GenSecretDistAllPoly
assert_axioms Xiphos.QROM.implGame34KeysDistAllPoly
assert_axioms Xiphos.QROM.implGame34CtDistAllPoly
assert_axioms Xiphos.QROM.implAeadIndCpaAdvAllPoly
assert_axioms Xiphos.QROM.implicitHqPolyPerBitBound
assert_axioms Xiphos.QROM.implicitHqGoodCoinsPolyPerBitBound
assert_axioms Xiphos.QROM.implBind7TablesAllPoly_eq_of_isIndPoly
assert_axioms Xiphos.QROM.implSampleRunAllPoly_eq
assert_axioms Xiphos.QROM.implOwCpaAdversaryAllPoly_eq
assert_axioms Xiphos.QROM.implIntCtxtAdversaryAllPoly_eq
assert_axioms Xiphos.QROM.implGame3GenSecretDistAllPoly_eq
assert_axioms Xiphos.QROM.implGame34KeysDistAllPoly_eq
assert_axioms Xiphos.QROM.implGame34CtDistAllPoly_eq
assert_axioms Xiphos.QROM.implAeadIndCpaAdvAllPoly_game_eq
assert_axioms Xiphos.QROM.implAeadIndCpaAdvAllPoly_adv_eq
assert_axioms Xiphos.QROM.probImplG3_all7_bitVecPolyOracle_eq
assert_axioms Xiphos.QROM.implOwCpaAdversary_bitVecPolyOracle_eq
assert_axioms Xiphos.QROM.implIntCtxtAdversary_bitVecPolyOracle_eq
assert_axioms Xiphos.QROM.implGame3GenSecretDist_bitVecPolyOracle_eq
assert_axioms Xiphos.QROM.honest_implicit_hq_poly_ind_cca2_u12_prob_le
assert_axioms Xiphos.QROM.honest_implicit_hq_goodCoins_poly_ind_cca2_u12_prob_le
assert_axioms Xiphos.QROM.kopis768_collWeight_markov_badKey_le
assert_axioms Xiphos.QROM.kopis1024_collWeight_markov_badKey_le
assert_axioms Xiphos.QROM.kopis768_implSampleRun_bitVecPolyOracle_collWeight_bridge
assert_axioms Xiphos.QROM.kopis1024_implSampleRun_bitVecPolyOracle_collWeight_bridge
assert_axioms Xiphos.QROM.isIndPoly_g3_hPk

-- P1 Executable Sparse D_FO & Quantum Support-Size Bounds (Xiphos/QROM/SparseDFO.lean)
assert_computable Xiphos.QROM.SparseDB.empty
assert_computable Xiphos.QROM.SparseDB.lookup
assert_computable Xiphos.QROM.SparseDB.set
assert_computable Xiphos.QROM.implicitHqRecordedOracleSparse +choice
assert_computable Xiphos.QROM.foMatchChecks +choice
assert_axioms Xiphos.QROM.SparseDB
assert_axioms Xiphos.QROM.SparseDB.NoDupKeys
assert_axioms Xiphos.QROM.SparseDB.Represents
assert_axioms Xiphos.QROM.sparseSupport
assert_axioms Xiphos.QROM.toSparseDB
assert_axioms Xiphos.QROM.ImplSupportSizeLe
assert_axioms Xiphos.QROM.SparseDB.noDupKeys_empty
assert_axioms Xiphos.QROM.SparseDB.lookup_empty
assert_axioms Xiphos.QROM.SparseDB.represents_empty
assert_axioms Xiphos.QROM.SparseDB.lookup_eq_some_iff_mem
assert_axioms Xiphos.QROM.SparseDB.noDupKeys_set
assert_axioms Xiphos.QROM.SparseDB.lookup_set
assert_axioms Xiphos.QROM.SparseDB.represents_set
assert_axioms Xiphos.QROM.SparseDB.length_set_le
assert_axioms Xiphos.QROM.mem_sparseSupport_iff
assert_axioms Xiphos.QROM.sparseSupport_card_eq_dbSize
assert_axioms Xiphos.QROM.SparseDB.length_eq_dbSize
assert_axioms Xiphos.QROM.toSparseDB_noDupKeys
assert_axioms Xiphos.QROM.toSparseDB_represents
assert_axioms Xiphos.QROM.toSparseDB_length_eq_dbSize
assert_axioms Xiphos.QROM.implicitHqRecordedOracleSparse_eq
assert_axioms Xiphos.QROM.implicitHqRecordedOracle_eq_sparseSupport
assert_axioms Xiphos.QROM.foMatchChecks_le_length
assert_axioms Xiphos.QROM.foMatchChecks_le_dbSize
assert_axioms Xiphos.QROM.ImplSupportSizeLe.mono
assert_axioms Xiphos.QROM.implSupportSizeLe_mixedInitState
assert_axioms Xiphos.QROM.implSupportSizeLe_compO
assert_axioms Xiphos.QROM.implSupportSizeLe_implCompHssStepOpt
assert_axioms Xiphos.QROM.implSupportSizeLe_implRecUnitary
assert_axioms Xiphos.QROM.implSupportSizeLe_mixedStateAtAux2
assert_axioms Xiphos.QROM.implSupportSizeLe_mixedStateAtAux2_pure
assert_axioms Xiphos.QROM.implSupportSizeLe_implG3StateRaw
assert_axioms Xiphos.QROM.implSupportSizeLe_implG2bStateBeforeRaw
assert_axioms Xiphos.QROM.implSupportSizeLe_implG2bStateRaw
assert_axioms Xiphos.QROM.pure_compO_sparse_cost_le
assert_axioms Xiphos.QROM.implG3StateRaw_sparse_cost_le

-- P1 Active qD = 1 Live QROM Witness Tests (Xiphos/QROM/ImplicitHqActiveTest.lean)
assert_axioms Xiphos.QROM.activeTypes
assert_axioms Xiphos.QROM.activeAlg
assert_axioms Xiphos.QROM.activeCfg
assert_axioms Xiphos.QROM.activeBridge
assert_axioms Xiphos.QROM.activeAdmissiblePk
assert_axioms Xiphos.QROM.activeTweak
assert_axioms Xiphos.QROM.activeQuery
assert_axioms Xiphos.QROM.activeZeroReg
assert_axioms Xiphos.QROM.activeAdv
assert_axioms Xiphos.QROM.activeNoDecapAdv
assert_axioms Xiphos.QROM.activeQuery_ne_challenge
assert_axioms Xiphos.QROM.activeAdv_qRO_eq_one
assert_axioms Xiphos.QROM.activeAdmissiblePk_nontrivial
assert_axioms Xiphos.QROM.active_pkeChallengeDfr_eq
assert_axioms Xiphos.QROM.active_hdfr
assert_axioms Xiphos.QROM.active_badPublishedKeyProb_eq
assert_axioms Xiphos.QROM.active_hspreadUnpub
assert_axioms Xiphos.QROM.active_hspread
assert_axioms Xiphos.QROM.active_hfresh
assert_axioms Xiphos.QROM.activeAdv_interactiveProb_eq
assert_axioms Xiphos.QROM.activeNoDecapAdv_lhs_eq_zero
assert_axioms Xiphos.QROM.active_probHonestGame0_true_ge
assert_axioms Xiphos.QROM.active_probHonestGame0_false_le
assert_axioms Xiphos.QROM.active_lhs_gt_one_div_32
assert_axioms Xiphos.QROM.active_aeadIndCpaAdvantage_eq_zero
assert_axioms Xiphos.QROM.active_sampler_adv_eq_zero
assert_axioms Xiphos.QROM.active_mlwrKeys_adv_eq_zero
assert_axioms Xiphos.QROM.active_mlwrCt_adv_eq_zero
assert_axioms Xiphos.QROM.active_aeadIntCtxtAdvantage_le
assert_axioms Xiphos.QROM.active_ow_prob_le
assert_axioms Xiphos.QROM.honest_implicit_hq_goodCoins_active_qD1_test
assert_axioms Xiphos.QROM.honest_implicit_hq_active_qD1_test

-- P2 Residual Reductions: Seeded OW Bridge, 66->28 ReducedLiveHop12Witness & Spec Bridges (Xiphos/QROM/ResidualReductions.lean)
assert_computable Xiphos.QROM.HonestCtxNoSs.toNoK +choice
assert_computable Xiphos.QROM.HonestCtxNoK.toNoKSsKdf +choice
assert_computable Xiphos.QROM.HonestCtxNoSsKdf.toNoKSsKdf +choice
assert_computable Xiphos.QROM.HonestSample.toNoKSsKdf +choice
assert_computable Xiphos.QROM.canonicalFoCheckWithKey +choice
assert_computable Xiphos.QROM.canonicalDiffOtherDecap +choice
assert_computable Xiphos.QROM.canonicalIntRealDecap +choice
assert_computable Xiphos.QROM.canonicalDiffRealDecap +choice
assert_computable Xiphos.QROM.canonicalIntOtherDecap +choice
assert_computable Xiphos.QROM.canonicalKdfDecap +choice
assert_axioms Xiphos.QROM.seededOwCpaGame
assert_axioms Xiphos.QROM.owGenSecretDist
assert_axioms Xiphos.QROM.implicitHqOwTerm
assert_axioms Xiphos.QROM.HonestCtxNoKSsKdf
assert_axioms Xiphos.QROM.ReducedLiveHop12Witness
assert_axioms Xiphos.QROM.canonicalKdfAlg
assert_axioms Xiphos.QROM.canonicalKdfProj
assert_axioms Xiphos.QROM.pmfDist_seededOwCpaGame_mKeyOwCpaGame_eq
assert_axioms Xiphos.QROM.seededOwCpaGame_dist_mKeyOwCpaGame_le
assert_axioms Xiphos.QROM.seededOwCpaGame_le_mKeyOwCpaGame_add_sampler
assert_axioms Xiphos.QROM.sqrt_seededOwCpaGame_le_add_sqrt_sampler
assert_axioms Xiphos.QROM.seededOwCpaGame_le_seededMlwr
assert_axioms Xiphos.QROM.seeded_mKeyOwCpa_of_matrix_le
assert_axioms Xiphos.QROM.implicitHqOwTerm_le_mKeyOwCpa_sqrt
assert_axioms Xiphos.QROM.implicitHqPerBitBound_le_mKeyOwCpa
assert_axioms Xiphos.QROM.implicitHqGoodCoinsPerBitBound_le_mKeyOwCpa
assert_axioms Xiphos.QROM.honest_implicit_hq_ind_cca2_u12_mKeyOwCpa_prob_le
assert_axioms Xiphos.QROM.honest_implicit_hq_goodCoins_ind_cca2_u12_mKeyOwCpa_prob_le
assert_axioms Xiphos.QROM.liveOwStepBound_le_mKeyOwCpa_sqrt
assert_axioms Xiphos.QROM.canonicalIntRealDecap_agree
assert_axioms Xiphos.QROM.canonicalDiffRealDecap_agree
assert_axioms Xiphos.QROM.canonicalIntOtherDecap_guardSame_eq_diffReal
assert_axioms Xiphos.QROM.canonicalKdfProj_isProj
assert_axioms Xiphos.QROM.reducedProbSameGuard_eq_diffStart
assert_axioms Xiphos.QROM.ReducedLiveHop12Witness.toLiveHop12Witness
assert_axioms Xiphos.QROM.reduced_live_hop12_conditional_prob_le
assert_axioms Xiphos.QROM.uniform_foOutput_pkeRand_eq
assert_axioms Xiphos.QROM.uniform_foTable_pkeRand_eq
assert_axioms Xiphos.QROM.kopis_serializePk_bijective
assert_computable Xiphos.QROM.r0Types +choice
assert_computable Xiphos.QROM.r0Alg +choice
assert_computable Xiphos.QROM.r0ZeroReg +choice
assert_axioms Xiphos.QROM.r0Config
assert_axioms Xiphos.QROM.r0Adv
assert_axioms Xiphos.QROM.r0Adv_qRO_eq_zero
assert_axioms Xiphos.QROM.r0_unpubDivError_eq_zero
assert_axioms Xiphos.QROM.r0_pkHashNoColl_nonvacuous
assert_axioms Xiphos.QROM.r0_probHonestGame1NoColl_lt_one
assert_axioms Xiphos.QROM.r0ReducedHop12Witness
assert_axioms Xiphos.QROM.reducedLiveHop12_q0_witness_exists
-- Wave 13 MED-N4: canonicalKdfDecap / hUnpub analysis and RES-M2/RES-M3 killers (Tier 2)
assert_axioms Xiphos.QROM.canonicalKdfDecap_diffEpk_ne_honestDecapOracle
assert_axioms Xiphos.QROM.canonicalKdfDecap_sameEpk_uses_programHFO
assert_axioms Xiphos.QROM.r0Diff_reducedProbNoUnpub_eq_eighth
assert_axioms Xiphos.QROM.r0Diff_probHonestGame1NoColl_eq_eighth
assert_axioms Xiphos.QROM.r0Diff_reducedProbGuarded_eq_zero
assert_axioms Xiphos.QROM.reducedLiveHop12_q1_witness_exists
assert_axioms Xiphos.QROM.reducedProbNoUnpub_q0_qss1_hUnpub_false
assert_axioms Xiphos.QROM.reducedLiveHop12_q0_qss1_isEmpty
-- Wave 13 Joint Non-Vacuity Witnesses (MED-N3; Kopis-768/1024, M = 10^6, m = 256; Tier 2)
assert_axioms Xiphos.Meta.InhabitanceTests.kopisDivs1M_injective
assert_axioms Xiphos.Meta.InhabitanceTests.kopisWitnessQAdv_qRO
assert_axioms Xiphos.Meta.InhabitanceTests.kopis768_implicit_hq_tight_joint_witness
assert_axioms Xiphos.Meta.InhabitanceTests.kopis1024_implicit_hq_tight_joint_witness
assert_axioms Xiphos.Meta.InhabitanceTests.kopis768_unified_rom_242_joint_witness
assert_axioms Xiphos.Meta.InhabitanceTests.kopis1024_unified_rom_242_joint_witness

-- Single-file Audit Entrypoint Aliases for Wave 12 (Xiphos/TrustedDefs.lean; Tier 2)
assert_axioms Xiphos.TrustedDefs.kopis768_pke_decrypt_fail_prob_le_of_independence_tight
assert_axioms Xiphos.TrustedDefs.kopis1024_pke_decrypt_fail_prob_le_of_independence_tight
assert_axioms Xiphos.TrustedDefs.kopis768_pke_decrypt_fail_prob_le_of_tail_le
assert_axioms Xiphos.TrustedDefs.kopis1024_pke_decrypt_fail_prob_le_of_tail_le
assert_axioms Xiphos.TrustedDefs.kopis768_publishedKeyDfrBound_of_independence
assert_axioms Xiphos.TrustedDefs.kopis1024_publishedKeyDfrBound_of_independence
assert_axioms Xiphos.TrustedDefs.kopis768_unifiedRom_hDFR_of_tail_le
assert_axioms Xiphos.TrustedDefs.kopis1024_unifiedRom_hDFR_of_tail_le
assert_axioms Xiphos.TrustedDefs.max_key_expect_sharp_counterexample
assert_axioms Xiphos.TrustedDefs.kopis768_admissibleSeededKeySpreadA4_242
assert_axioms Xiphos.TrustedDefs.kopis1024_admissibleSeededKeySpreadA4_242
assert_axioms Xiphos.TrustedDefs.kopis768_implicit_hq_tight_spread_dfr_discharged_prob_le
assert_axioms Xiphos.TrustedDefs.kopis1024_implicit_hq_tight_spread_dfr_discharged_prob_le
assert_axioms Xiphos.TrustedDefs.kopis768_implicit_hq_goodCoins_spread_discharged_prob_le
assert_axioms Xiphos.TrustedDefs.kopis1024_implicit_hq_goodCoins_spread_discharged_prob_le
assert_axioms Xiphos.TrustedDefs.kopis768_unified_rom_spread_discharged_242
assert_axioms Xiphos.TrustedDefs.kopis1024_unified_rom_spread_discharged_242

-- Wave 14 M2: Concrete Exported Xiphos-768/1024 Configs & Laws (Xiphos/Kopis/ConcreteConfigs.lean; Tier 2)
assert_axioms Xiphos.Kopis.ConcreteConfigs.bitVec256EquivBytes32_eq_bitVec256ToBytes32
assert_axioms Xiphos.Kopis.ConcreteConfigs.concrete_xiphos768_dist_eq
assert_axioms Xiphos.Kopis.ConcreteConfigs.concrete_xiphos1024_dist_eq
assert_axioms Xiphos.Kopis.ConcreteConfigs.concrete_xiphos768_codec_eq
assert_axioms Xiphos.Kopis.ConcreteConfigs.concrete_xiphos1024_codec_eq
assert_axioms Xiphos.Kopis.ConcreteConfigs.concrete_xiphos768_sample_counts
assert_axioms Xiphos.Kopis.ConcreteConfigs.concrete_xiphos1024_sample_counts
assert_axioms Xiphos.Kopis.ConcreteConfigs.concrete_xiphos768_env_equations
assert_axioms Xiphos.Kopis.ConcreteConfigs.concrete_xiphos1024_env_equations
assert_axioms Xiphos.Kopis.ConcreteConfigs.concrete_xiphos768_idealHkg_to_modelKeyDist_le
assert_axioms Xiphos.Kopis.ConcreteConfigs.concrete_xiphos1024_idealHkg_to_modelKeyDist_le
assert_axioms Xiphos.Kopis.ConcreteConfigs.concrete_xiphos768_unlink_env_eq
assert_axioms Xiphos.Kopis.ConcreteConfigs.concrete_xiphos1024_unlink_env_eq
assert_axioms Xiphos.Kopis.ConcreteConfigs.concrete_xiphos768_qrom_unlinkability_capstone
assert_axioms Xiphos.Kopis.ConcreteConfigs.concrete_xiphos1024_qrom_unlinkability_capstone
assert_axioms Xiphos.Kopis.ConcreteConfigs.concrete_xiphos768_unified_rom_capstone_of_dfr
assert_axioms Xiphos.Kopis.ConcreteConfigs.concrete_xiphos1024_unified_rom_capstone_of_dfr
assert_axioms Xiphos.Kopis.ConcreteConfigs.cbdSecretPMF_xiphos768_ne_pure
assert_axioms Xiphos.Kopis.ConcreteConfigs.cbdSecretPMF_xiphos1024_ne_pure
assert_axioms Xiphos.Kopis.ConcreteConfigs.cbdSecretPMF_xiphos768_ne_uniform
assert_axioms Xiphos.Kopis.ConcreteConfigs.cbdSecretPMF_xiphos1024_ne_uniform
assert_axioms Xiphos.Kopis.ConcreteConfigs.mutated_xiphos768_encSecretDist_ne
assert_axioms Xiphos.Kopis.ConcreteConfigs.mutated_xiphos1024_encSecretDist_ne

-- Wave 14 G5: Wire-Output Parser, Replay Relations & Note-Context Decap (Xiphos/Security/WireDecap.lean; Tier 2)
assert_axioms Xiphos.Security.EpkParserCanonical.eq_of_parse_eq
assert_axioms Xiphos.Security.parseWireOutput_eq_parsed_iff
assert_axioms Xiphos.Security.exactWireReplayRel_eq_true_iff
assert_axioms Xiphos.Security.exactWireReplayRel_implies_projectedTriple
assert_axioms Xiphos.Security.projectedTripleReplayRel_implies_ctX
assert_axioms Xiphos.Security.wireDecapU12_botMalformed
assert_axioms Xiphos.Security.wireDecapU12Comp_malformed_eq
assert_axioms Xiphos.Security.wireDecapU12Comp_runTables_eq_wireDecapU12
assert_axioms Xiphos.Security.wireDecapU12_eq_decapU12With_of_parse
assert_axioms Xiphos.Security.wireDecapU12_collapse_eq_decapU12With_of_parse
assert_axioms Xiphos.Security.wireDecapOracle_projected_eq_decapU12Oracle
assert_axioms Xiphos.Security.wireDecapOracle_ctX_eq_guard
assert_axioms Xiphos.Security.wireQueries_length_le
assert_axioms Xiphos.Security.runWireAdv_congr_of_agree
assert_axioms Xiphos.Security.wire_exact_to_projected_toOption_prob_le
assert_axioms Xiphos.Security.wire_exact_to_projectedStage2_prob_le
assert_axioms Xiphos.Security.wire_exact_eq_projected_toOption_of_binding_canon
assert_axioms Xiphos.Security.wire_exact_eq_projected_toOption_of_epkCheck
assert_axioms Xiphos.Security.wire_exact_ne_projected_stage1_on_mutated_ctx
assert_axioms Xiphos.Security.wire_replay_ne_projected_replay_witness
assert_axioms Xiphos.Security.wire_reduction_nonvacuity_witness

-- Wave 14 M1: Draft-Faithful 3-Key Distinct-Label Unlinkability (Xiphos/Security/DraftUnlinkability.lean; Tier 2)
assert_axioms Xiphos.Security.distinctTripleDivs_nonempty_of_three_le_card
assert_axioms Xiphos.Security.distinct_labels_same_seed_keeps_queries_distinct
assert_axioms Xiphos.Security.draftThreeKeyView_labels_distinct
assert_axioms Xiphos.Security.draft_helper_admits_equal_d0_d1
assert_axioms Xiphos.Security.distinctTripleDivs_rejects_equal_d0_d1
assert_axioms Xiphos.Security.distinctTripleDivs_fin3_nonempty
assert_axioms Xiphos.Security.distinctTripleDivs_fin3_card
assert_axioms Xiphos.Security.draft_helper_strictly_weaker_than_distinct
assert_axioms Xiphos.Security.equal_d0_d1_same_seed_forces_equal_wire_seed
assert_axioms Xiphos.Security.repeated_challenge_label_distinguishes
assert_axioms Xiphos.Security.draftThreeKeyView_preserves_labels
assert_axioms Xiphos.Security.collProb_le_one
assert_axioms Xiphos.Security.collProb_uniform
assert_axioms Xiphos.Security.collProb_prod
assert_axioms Xiphos.Security.collProb_lt_one_of_exists_ne
assert_axioms Xiphos.Security.exists_ne_uniform_support
assert_axioms Xiphos.Security.distinctPairDist_hasSum
assert_axioms Xiphos.Security.distinctPairDist_support_ne
assert_axioms Xiphos.Security.indepPairGame_true_eq_distinct_add_diag
assert_axioms Xiphos.Security.distinctPairGame_true_eq_sub_div
assert_axioms Xiphos.Security.distinct_wallets_cond_prob_le
assert_axioms Xiphos.Security.distinct_wallets_prob_le_of_indep
assert_axioms Xiphos.Security.distinct_wallets_uniform_pmfDist_le
assert_axioms Xiphos.Security.distinct_wallets_uniform_cond_prob_le
assert_axioms Xiphos.Security.distinct_full_keys_pmfDist_le
assert_axioms Xiphos.Security.draft_three_key_unlinkability_fixed_prob_le
assert_axioms Xiphos.Security.draft_three_key_unlinkability_indep_prob_le
assert_axioms Xiphos.Security.draft_three_key_unlinkability_distinct_prob_le
assert_axioms Xiphos.Security.draft_three_key_unlinkability_distinct_uniform_cond_prob_le
assert_axioms Xiphos.Security.draftThreeKeyQromInnerProb_mem_Icc
assert_axioms Xiphos.Security.draft_three_key_qrom_unlinkability_fixed_prob_le
assert_axioms Xiphos.Security.draft_three_key_qrom_unlinkability_fixed_raw_prob_le
assert_axioms Xiphos.Security.draft_three_key_qrom_unlinkability_indep_prob_le
assert_axioms Xiphos.Security.draft_three_key_qrom_unlinkability_distinct_prob_le

-- Wave 14 G3: Shared-Table QROM Unlinkability with Collisions & Averaging (Xiphos/QROM/SharedTableUnlink.lean; Tier 2)
assert_axioms Xiphos.QROM.SharedTableUnlinkEnv.rhoOfTable_eq_on_collision
assert_axioms Xiphos.QROM.SharedTableUnlinkEnv.viewOfTable_eq_viewOfRho
assert_axioms Xiphos.QROM.SharedTableUnlinkEnv.probQromGuessSharedTable_eq_offDiag_add_diag
assert_axioms Xiphos.QROM.probQromGuessSharedTable_eq_avg_fixedBase
assert_axioms Xiphos.QROM.probQromGuessSharedTableFixedBase_le_withBad_one
assert_axioms Xiphos.QROM.probQromGuessSharedTableFixedBase_le_noColl_add
assert_axioms Xiphos.QROM.probQromGuessSharedTableFixedBase_le
assert_axioms Xiphos.QROM.xiphos_shared_table_qrom_unlinkability_avg_prob_le
assert_axioms Xiphos.QROM.xiphos_shared_table_qrom_unlinkability_exists_worst_base_le
assert_axioms Xiphos.QROM.xiphos_shared_table_qrom_unlinkability_prob_le
assert_axioms Xiphos.QROM.witness_collision_shared_vs_oracle01
assert_axioms Xiphos.QROM.witness_diag_pos_and_strictly_gt_noColl

-- Wave 14 M3: Private-Coin Averaging, Cost Accounting & Full-H_FO Split (Xiphos/Security/PrivateCoinsAndCost.lean; Tier 2)
assert_axioms Xiphos.Security.canonicalFoSimCost_full_eq_two_mul_projected
assert_axioms Xiphos.Security.pmf_avg_le_iSup
assert_axioms Xiphos.Security.exists_max_coin_ge_avg
assert_axioms Xiphos.Security.pmfDist_bind_avg_le
assert_axioms Xiphos.Security.pmfDist_toReal_eq_abs
assert_axioms Xiphos.Security.rand_pmfDist_toReal_avg_le
assert_axioms Xiphos.Security.mlwrAdvantage_coinDist_cancel_le
assert_axioms Xiphos.Security.unifiedStatTerm_eq_rom_add_scheme
assert_axioms Xiphos.Security.unifiedStatTerm_mono
assert_axioms Xiphos.Security.xiphos_unified_rom_comp_add_stat_prob_le
assert_axioms Xiphos.Security.rand_unified_rom_ind_cca2_u12_prob_le
assert_axioms Xiphos.Security.rand_unified_rom_ind_cca2_u12_max_coin_prob_le
assert_axioms Xiphos.Security.rand_adaptive_seeded_unlinkability_prob_le
assert_axioms Xiphos.Security.unifiedCapTotal_eq_stat_add_comp
assert_axioms Xiphos.Security.xiphos_unified_rom_stat_vs_comp_prob_le
assert_axioms Xiphos.Security.fullFo_map_pkeRand_eq_uniform
assert_axioms Xiphos.Security.fullFo_foOutput_map_pkeRand_eq_uniform
assert_axioms Xiphos.Security.fullFo_bind_snd_eq
assert_axioms Xiphos.Security.fullFo_spread_eq_projected
assert_axioms Xiphos.Security.projFoComp_queryBound
assert_axioms Xiphos.Security.projFoComp_runRandom_fst_eq
assert_axioms Xiphos.Security.projFoComp_runRandom_nil_fst_eq
assert_axioms Xiphos.Security.witness_fixed_coin_game0_eq
assert_axioms Xiphos.Security.witness_rand_game0_eq_uniform
assert_axioms Xiphos.Security.witness_rand_strictly_differs_from_fixed_coins
assert_axioms Xiphos.Security.witness_rand_unified_rom_instantiated

-- Wave 14 G4: Adaptive-Schedule QROM Simulation (Xiphos/QROM/AdaptiveSchedule.lean; Tier 2)
assert_axioms Xiphos.QROM.norm_uniformBitVecState
assert_axioms Xiphos.QROM.bitVecXorOracle_uniform_state_eq
assert_axioms Xiphos.QROM.multiXorOracle_uniform_state_eq
assert_axioms Xiphos.QROM.unifAncillaAmp_eq_prod
assert_axioms Xiphos.QROM.embedWithUniform_eq_prod_uniform
assert_axioms Xiphos.QROM.embedWithUniform_inner
assert_axioms Xiphos.QROM.embedWithUniform_norm
assert_axioms Xiphos.QROM.liftSimOp_apply
assert_axioms Xiphos.QROM.liftSimOp_isUnitary
assert_axioms Xiphos.QROM.liftSimOp_isProj
assert_axioms Xiphos.QROM.measProb_liftSimOp_embedWithUniform
assert_axioms Xiphos.QROM.ctrlSwapYFun_involutive
assert_axioms Xiphos.QROM.ctrlSwapY_isUnitary
assert_axioms Xiphos.QROM.condOracle_isUnitary
assert_axioms Xiphos.QROM.ctrlSwapY_multiXorOracle_embedWithUniform
assert_axioms Xiphos.QROM.selectXorOracle_isUnitary
assert_axioms Xiphos.QROM.selectXorOracleOn_eq_selectXorOracle
assert_axioms Xiphos.QROM.postComposeLast_isUnitary
assert_axioms Xiphos.QROM.runBlockOp_postComposeLast
assert_axioms Xiphos.QROM.concatBlockUnitaries_isUnitary
assert_axioms Xiphos.QROM.runBlockOp_append_concat
assert_axioms Xiphos.QROM.passUnitaries_isUnitary
assert_axioms Xiphos.QROM.runBlockOp_passUnitaries_embedWithUniform
assert_axioms Xiphos.QROM.runBlockOp_passUnitaries_all_embedWithUniform
assert_axioms Xiphos.QROM.repeatList_count_of_nodup_mem
assert_axioms Xiphos.QROM.runAdaptBlockAux_isUnitary
assert_axioms Xiphos.QROM.runAdaptBlock_isUnitary
assert_axioms Xiphos.QROM.compileAdaptBlockAux_isUnitary
assert_axioms Xiphos.QROM.compileAdaptBlockUnitaries_isUnitary
assert_axioms Xiphos.QROM.runBlockOp_compileAdaptBlock_embedWithUniform
assert_axioms Xiphos.QROM.sum_norm_sq_adaptBranchStateAux
assert_axioms Xiphos.QROM.adaptiveSchedProb_nonneg
assert_axioms Xiphos.QROM.adaptiveSchedProb_le_one
assert_axioms Xiphos.QROM.adaptiveSched_branchState_eq
assert_axioms Xiphos.QROM.adaptiveSched_sim_to_fixedSched_eq
assert_axioms Xiphos.QROM.adaptiveSched_padded_query_counts
assert_axioms Xiphos.QROM.liftSelOp_isUnitary
assert_axioms Xiphos.QROM.liftSelOp_isProj
assert_axioms Xiphos.QROM.embedSel_norm
assert_axioms Xiphos.QROM.swapSel_isUnitary
assert_axioms Xiphos.QROM.padClassBlockUnitaries_isUnitary
assert_axioms Xiphos.QROM.runAdaptBlock_padClass_embedSel
assert_axioms Xiphos.QROM.classSched_toAdaptive_prob_eq
assert_axioms Xiphos.QROM.classSched_sim_to_fixedSched_eq
assert_axioms Xiphos.QROM.allXiphosOracles_nodup
assert_axioms Xiphos.QROM.mem_allXiphosOracles
assert_axioms Xiphos.QROM.adaptiveSchedXiphos_sim_eq
assert_axioms Xiphos.QROM.adaptiveSchedXiphos_padded_query_counts
assert_axioms Xiphos.QROM.classSchedXiphos_padded_query_counts
assert_axioms Xiphos.QROM.classSchedXiphos_sim_eq
assert_axioms Xiphos.QROM.adaptiveSchedUnlink_sim_eq
assert_axioms Xiphos.QROM.adaptiveSchedUnlink_padded_query_counts
assert_axioms Xiphos.QROM.classSchedUnlink_sim_eq
assert_axioms Xiphos.QROM.adaptiveSchedUnlink_seeded_prob_le
assert_axioms Xiphos.QROM.classSchedUnlink_seeded_prob_le
assert_axioms Xiphos.QROM.transcriptWitnessAdv_sched_depends_on_transcript
assert_axioms Xiphos.QROM.transcriptWitnessAdv_compiled_check
assert_axioms Xiphos.QROM.norm_superposWitnessInit
assert_axioms Xiphos.QROM.superposWitnessAdv_compiled_check
assert_axioms Xiphos.QROM.viewWitnessUnlinkAdv_check

-- Wave 14 G1: Adaptive Stateful Phase 1 & Standalone RoR KEM (Xiphos/Security/AdaptiveKEM.lean; Tier 2)
assert_axioms Xiphos.Security.ccaBind_queryBound
assert_axioms Xiphos.Security.card_challengeChoice
assert_axioms Xiphos.Security.adaptivePhase1_to_selective_prob_le
assert_axioms Xiphos.Security.adaptivePhase1_ind_cca2_u12_prob_le
assert_axioms Xiphos.Security.compileKemGame2_queryBound
assert_axioms Xiphos.Security.kemRor_cca2_advantage_le
assert_axioms Xiphos.Security.kemRorCpa_advantage_le
assert_axioms Xiphos.Security.adaptiveWitness_depends_on_oracle
assert_axioms Xiphos.Security.adaptiveWitness_depends_on_pubKey
assert_axioms Xiphos.Security.adaptiveWitness_phase2_depends_on_state

-- Wave 14 G2: Two-Recipient Ciphertext Anonymity (Xiphos/Security/CiphertextAnonymity.lean; Tier 2)
assert_axioms Xiphos.Security.TwoRecipientCcaQueryBound.swap
assert_axioms Xiphos.Security.TwoRecipientCcaQueryBound.mono
assert_axioms Xiphos.Security.decapU12Game0Comp_queryBound
assert_axioms Xiphos.Security.queryDivSeedsFin_queryBound
assert_axioms Xiphos.Security.anonCcaBind_queryBound
assert_axioms Xiphos.Security.liftRoToCca_queryBound
assert_axioms Xiphos.Security.compileCcaGame0_liftRoBind
assert_axioms Xiphos.Security.compileCcaGame2_liftRoBind_noFo
assert_axioms Xiphos.Security.compileDualSimW0Game0W1_queryBound
assert_axioms Xiphos.Security.compileDualSim_queryBound
assert_axioms Xiphos.Security.twoRecipientIdealDist_eq_aeadIndCpaGame
assert_axioms Xiphos.Security.twoRecipientIdealDist_eq_of_pt_eq
assert_axioms Xiphos.Security.inPkhRange_eq_true_iff
assert_axioms Xiphos.Security.findRecordedFo_filterRangePkh_eq
assert_axioms Xiphos.Security.hasRecordedMatch_filterRangePkh_eq
assert_axioms Xiphos.Security.simDecapU12Comp_congr_filter
assert_axioms Xiphos.Security.dualToW0Cca_queryBound
assert_axioms Xiphos.Security.compileCcaGame0_dualToW0Cca_eq
assert_axioms Xiphos.Security.dualToW1SimW0Cca_queryBound
assert_axioms Xiphos.Security.compileCcaGame0_dualToW1SimW0Cca_eq
assert_axioms Xiphos.Security.compileCcaGame2_dualToW1SimW0Cca_eq
assert_axioms Xiphos.Security.twoRecipientAnonGameDist_false_eq
assert_axioms Xiphos.Security.anon_H0_to_clean_le
assert_axioms Xiphos.Security.anon_clean_to_w1Game0_le
assert_axioms Xiphos.Security.anon_w1Game3_to_dualSim_le
assert_axioms Xiphos.Security.anon_dualSim_to_ideal_le
assert_axioms Xiphos.Security.twoRecipientAnon_side_to_ideal_le
assert_axioms Xiphos.Security.twoRecipientAnonGameDist_true_eq_swap
assert_axioms Xiphos.Security.twoRecipientIdealDist_true_eq_swap
assert_axioms Xiphos.Security.two_recipient_anon_prob_le
assert_axioms Xiphos.Security.two_recipient_anon_fixed_pt_prob_le
assert_axioms Xiphos.Security.malleable_aead_breaks_two_recipient_anon
assert_axioms Xiphos.Security.leaked_ss_and_ivk_breaks_two_recipient_anon
assert_axioms Xiphos.Security.distinct_epk_breaks_two_recipient_anon
assert_axioms Xiphos.Security.witnessAnonConfig_inhabited
assert_axioms Xiphos.Security.witnessAnon_keys_differ
assert_axioms Xiphos.Security.witnessAnon_distinguishes_recipients
assert_axioms Xiphos.Security.witnessAnonFixedPt_bound_applies

-- Wave 14 M4: Active Legacy Live-Theorem Instance & εTable13 Lower Bound (Xiphos/QROM/LiveActiveInstance.lean; Tier 2)
assert_axioms Xiphos.QROM.liveSimOracleFull_eq_canonicalSpec
assert_axioms Xiphos.QROM.liveSimOracleFull_complete_indep
assert_axioms Xiphos.QROM.simCandSsSet_card_le_one_of_msg_unique
assert_axioms Xiphos.QROM.activeMsgEnum_complete
assert_axioms Xiphos.QROM.activeMsgEnum_nodup
assert_axioms Xiphos.QROM.activeMsgEnum_nonempty
assert_axioms Xiphos.QROM.activeMsgEnum_length
assert_axioms Xiphos.QROM.activeAlg_pkeEncrypt_unique_msg
assert_axioms Xiphos.QROM.activeCfg_hMatchCap
assert_axioms Xiphos.QROM.active_probHonestGame1NoColl_false_eq_zero
assert_axioms Xiphos.QROM.active_probHonestGame1NoColl_true_eq
assert_axioms Xiphos.QROM.active_probHonestGame2NoColl_eq_zero
assert_axioms Xiphos.QROM.active_live_sampler_eq_zero
assert_axioms Xiphos.QROM.active_live_mlwrKeys_eq_zero
assert_axioms Xiphos.QROM.active_live_mlwrCt_eq_zero
assert_axioms Xiphos.QROM.active_live_aeadIndCpa_eq_zero
assert_axioms Xiphos.QROM.activeKdfAlg_avg_eq_game1NoColl
assert_axioms Xiphos.QROM.active_probSameStart_eq
assert_axioms Xiphos.QROM.activeLiveHop12Witness_table_gaps
assert_axioms Xiphos.QROM.active_live_intCtxt_le
assert_axioms Xiphos.QROM.active_live_ctColl_le
assert_axioms Xiphos.QROM.active_live_owStep_le
assert_axioms Xiphos.QROM.honest_live_qrom_active_instance
assert_axioms Xiphos.QROM.c2GapQd1Adv_qRO
assert_axioms Xiphos.QROM.c2GapQd1Adv_interactiveProb_eq
assert_axioms Xiphos.QROM.c2GapQd1_probHonestGame1NoColl_eq_one
assert_axioms Xiphos.QROM.c2GapQd1_probHonestGame2NoColl_eq_one
assert_axioms Xiphos.QROM.c2GapQd1_probSameStart_eq
assert_axioms Xiphos.QROM.c2GapQd1_forced_εTable13_lb
assert_axioms Xiphos.QROM.c2GapQd1_εTable13_pos_m4
assert_axioms Xiphos.QROM.c2GapQd1_exact_table_witness
assert_axioms Xiphos.QROM.r0SsKdfZeroProjAdv_qRO
assert_axioms Xiphos.QROM.reducedLiveHop12_q0_qss1_zeroProj_witness_exists
assert_axioms Xiphos.TrustedDefs.honest_implicit_hq_tight_ind_cca2_u12_prob_le
assert_axioms Xiphos.TrustedDefs.honest_implicit_hq_poly_ind_cca2_u12_prob_le
assert_axioms Xiphos.TrustedDefs.honest_implicit_hq_goodCoins_poly_ind_cca2_u12_prob_le
assert_axioms Xiphos.TrustedDefs.implicitHqRecordedOracleSparse
assert_axioms Xiphos.TrustedDefs.honest_implicit_hq_goodCoins_active_qD1_test
assert_axioms Xiphos.TrustedDefs.honest_implicit_hq_active_qD1_test
assert_axioms Xiphos.TrustedDefs.honest_implicit_hq_goodCoins_ind_cca2_u12_mKeyOwCpa_prob_le
assert_axioms Xiphos.TrustedDefs.reduced_live_hop12_conditional_prob_le
assert_axioms Xiphos.TrustedDefs.reducedLiveHop12_q0_witness_exists
