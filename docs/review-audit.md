# Review surface audit

[Short guide](review.md) · [Checked entry](../Xiphos/ReviewSurface.lean)

**Verdict.** The restatements preserve the pinned claims. Protocol coverage remains conditional.
The comparison uses base `7162cf8`. The R-numbers and old line ranges refer to
*What a Cryptographer Still Has to Read*, a separate walkthrough. The snapshot used for
counting was `docs/blog/human-review-walkthrough.md` at `9b5857f` on `docs/blog-human-review`.
That snapshot is outside this branch. The guide and crosswalk point to files in this tree
so readers can follow the claims without that checkout or access to Outline.

## What took time to read

* The old index had 123 abbreviations in 792 lines (including the unterminated final
  line) and named ten more objects in prose.
  Its nine headline names each forwarded once. The longest chains were inside the inferred
  types. For example, `unifiedCapTotal` hides `Game4AeadState` and then `MLWRInstance`.
  The quantum AEAD test inferred `LiveKdfTbl` and then `LiveKdfDom` for its saved state.
* `XiphosTypes` has 45 fields. The four fields of `UnifiedConfig` include a 12-field
  `Game234Config`. `HonestQromConfig` has ten fields, `HonestMlwrBridge` nine, and
  `KopisQromWiring` two. A name like “concrete” cannot tell a reader which fields the
  theorem fixes. The new constructors put the functions next to their laws.
* The historical ordering mixed final games with simulator attempts, arithmetic checks and
  examples of satisfiable premises. R-29 through R-32 and R-42 alone occupy 210 lines
  (1759–1945 and 2436–2458). The legacy witness records have 66 and 28 fields. Neither is
  an input to the implicit tight bounds. The two `randmat_cbd_helper` results are isolated
  random-matrix calculations. Outside their definitions, their names occur only in the old
  index and census in the base Lean tree.
* The [new guide](review.md) has 14 checkpoints and 236 lines, down from 42 and 2,581.
  This is a shorter reading route. The checked source grew. The 100-line entry and six
  subject modules total 1,747 lines, including 62 definitions, 78 anonymous checks, the
  coefficient-tail equivalence and 14 named bounds. The compatibility index retains 109
  abbreviations in 702 lines. None of the seven new modules declares an abbreviation.

## Measurements at each review name

Run `lake env lean scripts/review_inventory.lean` after building. To reproduce the baseline,
run the same script against a build of `7162cf8`. The script reads the elaborated environment.
The first hop is one if the review name is an abbreviation. Add the maximum number of
consecutive project abbreviations in its type, following their values until a substantive
definition, theorem or carrier. Generated projections do not count. This measures alias
expansions at the statement, not all dependency edges, proof steps or mouse clicks.
The new `def` bodies count as destinations. Their internal calls still matter to a reviewer.
“Premises” counts explicit Prop binders, including equalities and budget certificates.
It excludes instances and properties packed into structures.

| Result in `Xiphos.TrustedDefs` | Before | After | Premises, unchanged | Review object |
|---|---:|---:|---:|---|
| `xiphos_unified_rom_ind_cca2_u12_prob_le` | 3 | 0 | 3 | `ROM.gap` and `ROM.advantages` |
| `xiphos768_unified_rom_capstone_of_dfr` | 4 | 1 | 20 | `ROM.bound` with variable e |
| `xiphos1024_unified_rom_capstone_of_dfr` | 4 | 1 | 20 | Same |
| `xiphos768_unified_rom_capstone` | 4 | 1 | 20 | `ROM.bound` at e = 136 |
| `xiphos1024_unified_rom_capstone` | 4 | 1 | 20 | e = 165 |
| `adaptive_seeded_unlinkability_prob_le` | 1 | 0 | 0 | `Unlink.romGame` |
| `xiphos_interactive_qrom_seeded_unlinkability_prob_le` | 2 | 0 | 0 | `Unlink.qromWin` |
| `xiphos768_qrom_unlinkability_capstone` | 2 | 0 | 1 | Same, rank 3 sample count |
| `xiphos1024_qrom_unlinkability_capstone` | 2 | 0 | 1 | Same, rank 4 sample count |
| **Nine headlines** | **26** | **4** | **85** | Original headline section |
| `kopis768_unified_rom_spread_discharged_242` | 4 | 1 | 25 | `ROM.bound` plus two matrix costs |
| `kopis1024_unified_rom_spread_discharged_242` | 4 | 1 | 25 | Same |
| `honest_implicit_hq_tight_ind_cca2_u12_prob_le` | 3 | 0 | 5 | `Quantum.game0` and `Quantum.perBit` |
| `kopis768_implicit_hq_tight_spread_dfr_discharged_prob_le` | 3 | 1 | 5 | Challenge and expected maximum |
| `kopis1024_implicit_hq_tight_spread_dfr_discharged_prob_le` | 3 | 1 | 5 | Same |
| **All fourteen** | **43** | **8** | **150** | 85 + 2 × 25 + 3 × 5 premises |

The remaining single steps are type vocabulary such as `VecR`, a length-ℓ vector of
polynomials. Expanding all byte strings, polynomials and finite vectors in place would be
definitionally possible and would repeat encodings throughout the premises. We keep their
names. `ROM.game` calls the original challenge computation after `ROM.challenge` checks
its body at arbitrary M. Expanding it during the concrete equality check made the kernel
recurse through a million queries. The final source needs no raised resource limits.

## Where the longer checklist went

The short guide groups questions by what a reviewer must decide. It does not promote
separate extensions to the nine headline results. The table also tracks the findings
from the review at `f2f2693`.

| Walkthrough | Guide or source | Reason to keep the distinction |
|---|---|---|
| R-01–06 · G5, M5, I1 | 1–3, `ROM.configuration`, `hashes` | A total key agreement and a fixed callback cannot represent arbitrary wire context. The experimental note order changes observable rejection stages. Result equality does not preserve a trace. |
| R-07–08 | `Batch.lean` and `Fixtures/RustVectors.lean` | Completion identifiers and differential tests concern implementations. Neither is an input to these games. |
| R-09–11 · G1, G2, G4 | 2–3, 6–7, 11 | Challenge selection and the quantum schedule precede the view. Changing either changes the experiment. The bit chooses a plaintext for one recipient. |
| R-12 · G3, M1 | 9–10 | Keep wallet secrets independent, labels fresh for the challenge and the quantum denominator unconditional. `probQromGuessRaw` has a different collision rule. |
| R-13–16 · M2, M3 | 4, 6–7 | Seed visibility, ideal sampler laws, fresh-key acceptance, forgery lists and advantage normalization have distinct quantifiers. Tests have no runtime guarantee. |
| R-17–20 | 5, 13–14 | The expectation of a maximum, a challenge probability and a fixed-message marginal ask different questions. The sharpness example illustrates the distinction. |
| R-21–25 · D1 | 8, 12–14, `bridge` and `vectorLaw` | Restrict only the vector test to admissible generated matrices. An equation for the first vector cannot replace the failure-equivalence premise. |
| R-26–28 · D2 | 11–14 and `QROM/ImplicitHq*.lean` | Existence examples, sparse storage and polynomial oracles have separate obligations. The one-way budget is sufficient only with enough margin in the remaining terms. |
| R-29–32, R-42 · M4 | Compatibility index and `QROM/LiveActiveInstance.lean` | The older simulator needs explicit table errors. Its active example exercises a guard. It cannot discharge the tight theorem's premises. |
| R-33 · M5 | `Leakage/SideChannelBridge.lean` | The leaf contracts describe emitted events. Compiled timing remains external. |
| R-34–35 · G1, G2 | `Security/AdaptiveKEM.lean` and `CiphertextAnonymity.lean` | Separate phase-one, real-or-random and recipient games. A bound of at least one at the target size gives no useful advantage guarantee. |
| R-36–37 · G3, G4 | `QROM/SharedTableUnlink.lean` and `AdaptiveSchedule.lean` | The shared-table and padded-schedule results have different hypotheses. Neither grants adaptive scheduling to the confidentiality theorem. |
| R-38–39 · G5, M1 | `Security/WireDecap.lean` and `DraftUnlinkability.lean` | A single-query projection cannot replace a multi-query simulation. Pairwise distinct labels require the draft wrapper. |
| R-40–41 · M2, M3 | `Kopis/ConcreteConfigs.lean` and `Security/PrivateCoinsAndCost.lean` | Fix the actual codecs and ideal secret laws separately. Averaging over private coins permits different tests per coin. A cost record does not enforce an execution bound. |

All ten objects formerly indexed only in prose are accounted for. The four adversaries
and quantum environment now have explicit constructors, the two scored games have direct
bodies, and `coefficientTail_iff` handles the tail record. The raw quantum score and the
reduced live witness stay with the alternative experiments.

## Fidelity and gates

**Formalization faithfully follows the spec** for the restatement task. Every new bound
applies its original theorem. Checking equality of the two proof constants forces their
full types to agree. Proof irrelevance then identifies the proofs. This does not check
agreement between a specification and compiled code.

The fourteen names changed from `abbrev` to `theorem`. The binders retain their names,
order and implicitness. Some local `let` names and intermediate expressions in the types
changed. External tactics matching the old syntax may need to unfold a definition or
reduce a `let` before rewriting.

| Audit | Scope and result |
|---|---|
| `fv-preflight` | PASS. At `7757c06` all 14 names and the original results retain their direct pins. No changed census files, new axioms, admits, compiler-trust flags, reduction producers or extra premises. The noncomputable tests model distributions. |
| `spec-fidelity-audit` | PASS for signature, game and parameter preservation. The original spec and implementation gaps below remain. |
| `proof-comment-style` | PASS on new modules. The statements describe the game, binder roles and limits. The compatibility index routes readers to them. |
| Independent auditor | PASS after clarifying wallet priority in `7757c06` and the reply paths in the guide. Compared binders and signatures, checked all 109 remaining aliases, exercised four mutations and checked every guide excerpt. |
| Local CI | PASS. `lake build --wfail Xiphos MetaCheck CensusCheck`, 3,278 jobs. 319/319 endpoints, 0 csimp, no umbrella imports, 82/82 modules, three default targets. Only two comments changed in `TrustBoundary.lean`. All pin declarations match the base, with 1,262 axiom pins, 214 computability pins and zero native allowances. |
| Review inventory | `lake env lean scripts/review_inventory.lean` totals the 14 rows and checks the axiom dependencies of 116 constants under `Xiphos.Review`, including the helper `coefficientTail_iff`. It uses the standard set from `Xiphos.Meta.AxiomCheck`. The helper has no separate census pin. |
| Mutations | `python3 scripts/check_review_mutations.py` passed 21 clean controls and rejected 21 changes at the expected checks, including one model change. The original vector test also matched an earlier collision check. Since `9499eb8`, each edit must have a unique target and Lean must report the error at the intended proof. Resource exhaustion never counts as a rejection. CI runs both review scripts. |
| Vectors | PASS with the pinned JSON, SHA-256 and prototype `e990d64` source anchors. Ten 992-byte public keys and twenty 1,088-byte ciphertexts round-tripped. |
| Guide | 14/14 Lean excerpts match the source. Both diagrams rendered with `npx -y --package @mermaid-js/mermaid-cli mmdc`, exit 0, no syntax errors. The local npx rejects the redundant executable argument without `--package`. Verified all 16 blocks after publishing the child. |

**Spec wrong in a claim, implementation correctly ignores it.** The previous README
said the separate adaptive, KEM and anonymity games were absent. It now distinguishes
the scope of the headline statements from the separate extensions.

**Implementation faithfully implements the spec** for the sampled serialization and
arithmetic checks only. [Kopis parameters](https://c2sp.org/kopis@v1.0.0) and the prototype
constants agree with both review records. The [Xiphos draft](draft-str4d-xiphos.md) and
[privacy draft](draft-str4d-full-pq-privacy.md) require the closure order. The separate
experimental path in `crates/xiphos-zcash/src/deferred.rs` returns an accepted plaintext
for later note checks. The guide preserves that distinction.

**Formalization incomplete, independent of the spec.** Wire-level execution across
multiple queries, deployed key expansion, instantiated computational advantages, and
compiled timing require additional evidence. The games and bounds have proofs and
mutation tests. The Rust comparison has vector tests only. This change supplies no proof
or independent test for those outstanding deployment claims. The four cited ePrint
pages (2017/604, 2022/365, 2018/230, 2026/2268) were unavailable through the web reader.
The audit used the pinned definitions, in-tree drafts and local prototype. It did not
rederive the external papers or assess hardness.
