# Wave 10 External QROM Survey: `CatCrypt-core` vs `gamgee` vs `Xiphos`

> **Verification method & honesty note.** Both external repositories were shallow-cloned (`--depth 1`) outside the repo and inspected directly from Lean source files (theorem statements, proof headers, transitive imports, `lakefile`, `lake-manifest.json`, `lean-toolchain`, and `LICENSE`/`NOTICE`). **Neither external repo was built locally**: `CatCrypt-core` targets Lean `v4.37.0` with 18 Lake dependencies and `gamgee` targets Lean `v4.37.0-rc1` (documented peak ~20 GB RAM and ~9.7 GB disk for `lean/.lake`), whereas Xiphos is on Lean `v4.35.0` with Mathlib only. Therefore, axiom/sorry findings below are **source-inspection + transitive-import + grep verified**, not fresh `#print axioms` runs on compiled `.olean` files. No external code was vendored or copied into Xiphos.

---

## 1. Executive Summary Comparison

| Dimension | `spitters/CatCrypt-core` | `kpdemetriou/gamgee` | `xiphos-fv` (at `654844b`) |
|---|---|---|---|
| **Commit SHA (date)** | `8c0a0cc86699fcd02c455d4f8392cf48868caf66` (2026-12-26) | `76326b990de7bc3c0ccc9f9f71d6579b6b72e17b` (2026-12-08) | `654844b` (`wave10-qrom-rescope` base) |
| **Toolchain / Deps** | Lean `v4.37.0`; Mathlib `v4.37.0` + 17 deps (`QuantumFoundations`, `PolyFun`, `cslib`, `iris`, `hax-lean`, …) | Lean `v4.37.0-rc1`; Mathlib `v4.37.0-rc1` + `cslib-frontier` (`47b55328…`) + vendored `aeneas` | Lean `v4.35.0`; Mathlib `v4.35.0` only |
| **License** | **MIT** (compatible; 3 unrelated subdirs carry Apache-2.0 / CeCILL-B / MPL-2.0 per `NOTICE` — `Quantum/QROM/` and `Crypto/MLKEM/` are MIT) | **MIT** (compatible; `lean/vendor/aeneas/` separate, unused by `GamgeeProof`) | Dual **MIT / Apache-2.0** |
| **Scheme scope** | Single-key FIPS 203 FO⊥̸ (`ML-KEM-512` FIPS & PRF/XOF forms, plus `ML-KEM-768` & `ML-KEM-1024`) | Single-key **salted** FO⊥̸ (`qIndCcaBound_polyBSim`, generic over any PKE) + `gamgee128/192/256` code-based KEM | **Multi-key diversified** (`M` keys sharing `s`) Xiphos FO + AEAD + Berik `U-12` |
| **Model** | **QROM** (merged `G ⊕ J` superposition oracle) | **QROM** (superposition `G`, `J`, `RowXOF`) + ROM | **QROM** (7-oracle `MultiTables`) + ROM |
| **Decap queries** | **Classical** (`k` rounds, compiled to 4 oracle queries each in `HopDecapsNumericClose.lean`) | **Classical** (`qD` requests via `Service` in `QAdv`) | **Classical** (`qD` rounds in `InteractiveXiphosQAdv`) |
| **Oracle / O2H model** | Density-matrix / unitary channels (`QComp`, `QAdv`, `QAdvMR`); semi-classical O2H **proved** (`o2h_semiclassical`, `4√(q·Pr[Find])`) | Hilbert-space `EuclideanSpace` (`QAdv`, `QAttack`); semi-classical O2H **proved** (`semiClassicalO2HPrefix`) | `QState` / `QAlg` + Zhandry compressed oracle (`CompressedOracle.lean`) + two-oracle O2H (`MultiOracle.lean`, `O2H.lean`) |
| **Decap simulator efficiency** | **Efficient (poly-time on paper)**: implicit random table `H_q(c)` (after resampling `G` to good coins) + Zhandry `2q`-wise independent polynomials (`qRedPoly`, `polyG`/`polyJ`/`polyH`/`polyT` over `GF(2^6400)`) | **Efficient (poly-time on paper)**: implicit random table `H̃(c)` (`bService`) + Zhandry `2q`-wise independent polynomials (`polyBSim`, `simPerfect_of_kWiseUniform`) | **Unbounded brute-force**: `liveSimOracleFull` searches `msgEnum × Fin M` over a total `H_FO` table (requires `hMsgComplete`) |
| **Failure-term shape** | **`√δ`** (`8q'√δ + δ + 8q''√δ`) — SXY18/JZCWM18 resampling | **Linear in `δ` (`q²·δ`)**: `8(qG+qD+1)²δ + 8(qG+1)²δ` via Zhandry polynomial method + Markov inequality | **`(qD + 1)·δInd`** linear in `δ` via `CanonicalMFfpNgGame` (component-level; `LiveHop12Witness.ffpGame` not yet pinned at `654844b`) |
| **Spreadness / collision** | **`collWeight`** (key-averaged coin-collision prob, **proved** `≤ 2⁻¹³⁷` for 512, `≤ 2⁻⁷¹` for 768, `≤ 2⁻⁶⁹⁴` for 1024) — no worst-case `γ`-spreadness! | **`CollisionBound`** (`E_pk[max_{m,m'} Pr_{θ,θ'}[Enc(m;θ)=Enc(m';θ')]] ≤ ε`), plus 3 expander models (seed, injective, merged-hash) | Worst-case `γ`-spreadness assumed (`FixedKeySeededSpreadAssumptionA4` **disproved** at `pk = ⟨0,0⟩`; `AdmissibleKeySeededSpreadAssumptionA4` unproved for Kopis) + `matchCap` |
| **Hop-witness coupling** | **No hop witness struct** — hops proved universally over all `A : KEMQAdv` | **No hop witness struct** — `qIndCcaBound_polyBSim` proves all 6 hops (`SeedRewrite`…`GoodCoinsOut`) internally for all `A` | **Conditional on `LiveHop12Witness`** (Fable C2 table mismatch + Carbon 3.1 / Fable C3 witness-chosen fields open at `654844b`) |
| **`sorry` / `admit` / `axiom` / `native_decide`** | `lakefile.lean` sets `-E hasSorry`. **0 `sorry`/`admit`/`axiom`** in `Quantum/QROM/` & `Crypto/MLKEM/`. **`native_decide` IS used** in `CorrectnessCompressed.lean:661` and `CorrectnessCompressed512.lean:367` (reaches `MLKEM768QROM` & `MLKEM512QROMNumericWitness`; does **not** reach `MLKEM512QROMNumeric` or `CollisionSpreadIdeal`). | **0** `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `@[extern]`, `unsafe`, `opaque`, `partial def`, `@[csimp]` across all of `GamgeeProof/` (excl. comparator `Claims.lean`) and `GamgeeRustProof/`. Includes `lake comparator` configs. | **0** `sorry`, `admit`, `axiom`, `native_decide`, `@[csimp]` (enforced by `TrustBoundary.lean` + 6 CI gates; 736 pins at `654844b`). |
| **DFR in headline theorem** | ML-KEM-512 FIPS/PRF keep `corrWorst` symbolic (`2⁻¹³⁹` not proved); ML-KEM-768 proves `≤ 2⁻⁹⁰` (via `native_decide`); ML-KEM-1024 proves `≤ 2⁻¹⁰⁹` (via `decide +kernel`). | Kernel-checked certificates in `C001..C108.lean`: `2⁻¹³³·⁷` (128), `2⁻²⁰⁶·⁷` (192), `2⁻²⁶⁵·⁴` (256), no independence heuristic. | External assumptions `2⁻¹³⁶` / `2⁻¹⁶⁵` plugged into `norm_num`; `Kopis.DFR` proves conditional fixed-message `2⁻¹³¹`/`2⁻¹⁵⁹` (union `2⁻¹¹¹`/`2⁻¹³⁹`). |

---

## 2. Detailed Verified Analysis: `spitters/CatCrypt-core`

- **Commit:** `8c0a0cc86699fcd02c455d4f8392cf48868caf66` (2026-12-26).
- **License:** MIT (`LICENSE`). `NOTICE` lists 3 redistributed third-party subtrees under Apache-2.0 (`Crypto/TLS/Bertie/Extraction.lean`), CeCILL-B (`Crypto/CryptoVerifLogic/Import/`), and MPL-2.0 (5 files in `Crypto/Symbolic/`). None of those touch `Quantum/QROM/` or `Crypto/MLKEM/`.
- **Build hygiene:** `lakefile.lean` configures `moreLeanArgs := #["-E", "hasSorry"]`, making `sorryAx` a hard build error.

### 2.1 Checking `CatCryptCore/Crypto/MLKEM/QROM.md` Claims Against Actual Lean Source

| Claim in `QROM.md` | Verified in Lean? | Evidence / Nuance |
|---|---|---|
| Headline `mlkem512_qindcca_fips_two_pow` bounds `qINDCCAAdvantage` with `corrWorst` symbolic, collision term `2⁻¹³⁷`, rejection term `2⁻²⁵⁶`, and `qMLWEWorstBound` | **Yes** | `MLKEM512QROMNumeric.lean:257-280`. Explicitly keeps `mlkem512CompressedScheme.corrWorst` symbolic (matches `QROM.md` §1: `2⁻¹³⁹` is not proved). |
| Headline `mlkem512_qindcca_prf_two_pow` (and `_136`) models `PRF_η` as a QROM and XOF matrix with `xofHop ≤ 2⁻¹⁷⁰` | **Yes** | `CollisionSpreadIdeal.lean:207-230, 276-346`. Explicitly notes in docstring that modeling `PRF_η` as a QROM is stronger than the Kyber PRF assumption. |
| "Uses the three standard Lean axioms" | **Consistent for ML-KEM-512 headlines; caveat for 768 & witness** | Transitive import closure of `MLKEM512QROMNumeric.lean` (219 modules) and `CollisionSpreadIdeal.lean` (220 modules) contains **zero** imports of `CorrectnessCompressed*` and **zero** `native_decide`. **However**, `MLKEM512QROMNumericWitness.lean` and `MLKEM768QROM.lean` transitively import `CorrectnessCompressed.lean:661`, where `roundPatternOkNat_all` uses **`native_decide`** (with `set_option linter.style.native false`) — flowing directly into `roundMgf_six_fifths_le` → `mlkem768Compressed_corrWorst_le_two_pow` → `mlkem768_qindcca_fips_two_pow` (`MLKEM768QROM.lean:328`). `MLKEM1024Bounds.lean:122` avoids this by using `decide +kernel` (its comment notes `native_decide` failed to find compiled code for imported `cbdTwoMgfNat`). Raw keyword grep also hit `admit` in doc comments (`ApproxRelational.lean`, `RelationalWP.lean`) and `sorry`/`implemented_by`/`@[extern]`/`@[csimp]` in `Tactics/` metaprogramming files — none of these were observed as proof-term axioms in `Quantum/QROM/` or `Crypto/MLKEM/`. |
| Semi-classical O2H is proved on state vectors/projectors with constant `2√(q·Pr[Find])` / `4√(q·Pr[Find])` | **Yes** | `Quantum/QROM/O2HTheorem.lean` proves `nrm_chainOp_sub_le`, `o2h_semiclassical`, and `o2h` directly over `chainOp` and `scStates`. |
| Decapsulation simulator requires no secret key and no brute-force loop in the reduction | **Nuanced (2-step)** | `HopDecaps.lean:87-170` defines `simKeyAt` using classical `∃ m, encOf enc T m = c` (noncomputable lookup) **only as an intermediate game** to show `prWinKEM ≈ prWinKEMSim`. The actual `qRedPoly` reductions (`PolyOracle.lean`) replace `G, J, Hq, T` with **`2q`-wise independent polynomials** (`polyG`, `polyJ`, `polyH`, `polyT` over `GaloisField 2 6400`), answering decapsulation via **`Hq(c)`** (no `∃ m` scan and no `sk`!). |
| `collWeight ≤ 2⁻¹³⁷` replaces worst-case `γ`-spreadness | **Yes** | `Quantum/QROM/CollisionWeight.lean:74-224` defines `collProb` and `collWeight`, proves `collWeight_le_of_isSpread` (relaxing `Scheme.IsSpread`), and proves `coinSpreadWeight_eq_collWeight`. `MLKEM512QROMNumeric.lean:241-250` proves `collWeight_le_two_pow` symbolically with zero `native_decide`. `MLKEM768QROM.lean:270` proves `≤ 2⁻⁷¹`; `MLKEM1024QROM.lean:84` uses `≤ 2⁻⁶⁹⁴`. |
| Multi-round adversary normal form | **Yes** | `Quantum/QROM/KEMAdvNormalFormMR.lean` compiles any `KEMQAdv` into `nfKEM A` with uniform `permRound` rounds, preserving `qINDCCAAdvantage` identically. |

### 2.2 Exact Limitations / Modeling Assumptions of `CatCrypt-core`
- **Square-root correctness loss:** Failure enters as `8q'√δ + δ + 8q''√δ` (not linear in `δ`).
- **Key derivation omitted:** `(ρ, σ) = G(d ‖ z)` is not modeled (`QROM.md` §4).
- **Stronger PRF idealization in PRF form:** `PRF_η` is modeled as a QROM (not a PRF).
- **Pure-state adversary assumption:** `KEMQAdv.pure` assumes pure initial states (`KEMQuantumGame.lean:254` notes purification of mixed states is not proved there).
- **Single-key FO only:** No multi-key diversification, no AEAD layer, no `U-12` note binding.
- **Concrete `q` / `k` efficiency:** `QROM.md` notes polynomial-time reductions on paper; `polyG`/`polyJ`/`polyH`/`polyT` use `GaloisField 2 6400` (`MLKEM512QROMFinal.lean:264-289`).

---

## 3. Detailed Verified Analysis: `kpdemetriou/gamgee`

- **Commit:** `76326b990de7bc3c0ccc9f9f71d6579b6b72e17b` (2026-12-08, tag "Gamgee 1.0.0").
- **License:** MIT (`LICENSE-MIT`).
- **Build & verification discipline:**
  - `lean/GamgeeProof/` contains **zero** hits for `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `@[extern]`, `unsafe`, `opaque`, `partial def`, `@[csimp]` (excluding `Claims.lean`, the comparator challenge file).
  - Ships `lean/comparator-GamgeeProof.json` and `lean/comparator-GamgeeRustProof.json` for Lean's `lake comparator` (re-checking `Front.lean` statements against `Claims.lean` inside a sandbox).
  - Heavy proof bodies are flattened/minified in `DenseM.lean` (12,351 lines), with clean human-readable statements in `SpecM.lean` (1,843 lines), `Spec.lean` (5,840 lines), and `Front.lean` (1,490 lines).

### 3.1 What `gamgee` Actually Proves (Source-Verified)

| Theorem (`GamgeeProof/Front.lean` / `DenseM.lean`) | What It Proves |
|---|---|
| `Cslib.Quantum.O2H.semiClassicalO2HPrefix` (`Front.lean:514`, `DenseM.lean:3193`) | Semi-classical O2H (AHU19 Thm. 1) allowing a classical oracle `Service` (e.g., decapsulation) alongside quantum prefix queries. |
| `Cslib.Quantum.O2H.semiClassicalSearchPrefix` (`Front.lean:533`, `DenseM.lean:3407`) | Semi-classical search bound with classical `Service`. |
| `Cslib.Quantum.QROM.simPerfect_of_kWiseUniform` (`Front.lean:678`, `DenseM.lean:7571`) | Zhandry 2012 Thm. 6.1: any `2q`-wise uniform oracle simulation is **exact** (`SimPerfect`) against every prefix with `≤ q` table reads (both coherent and classical reads!). |
| `Gamgee.SaltedFO.JointKEM.goodCoinsIn` (`Front.lean:666`, `DenseM.lean:6892`) & `goodCoinsOut` (`Front.lean:663`, `DenseM.lean:6572`) | Discharges both good-coin resampling hops (`G1 → G2` and `G4 → G5`). |
| `Gamgee.SaltedFO.JointKEM.qIndCcaBound_polyBSim` (`Front.lean:715`, `DenseM.lean:10013`) | **Generic salted FO⊥̸ QROM IND-CCA theorem with NO hop hypotheses:** `S.qIndCcaAdvantage A ≤ hopsBoundGDPB qG qJ qD p δ + challengeBound qG (S.toScheme.pke.qCpaAdvantage (S.qCpaReduction (polyBSim qG qJ qD tc th tj tg) A)) pM |M| ε`. Here `hopsBoundGDPB = 2 qJ √p + 8 (qG + qD + 1)² δ + 8 (qG + 1)² δ` (**linear in `δ`!**) and `challengeBound = 2 √((qG + 1)(2 ε_CPA + 4 qG pM + |M| ε))`. |
| `Gamgee.Fam.seededProgramming` (`Front.lean:898`) | Removes `qRow` (matrix-expander queries) from the bound via `progRow` using any `2 qRow`-perfect RowXOF simulation. |
| `Gamgee.QCCA.gamgee128_qcca` (`Front.lean:1041`, `Spec.lean:3441-3510`) | Concrete `gamgee128` QROM IND-CCA bound with `polyBSim`, `qccaBound`, `2⁻¹³³·⁷` kernel-checked DFR, explicit `xofAdv` terms, and single-row/column decision decoding reductions (86 + 90). (Plus `gamgee192_qcca`, `gamgee256_qcca`, `_realKeys`, `_merged`, `_depth`, `_search`.) |

### 3.2 Exact Limitations / Modeling Assumptions of `gamgee`
- **Failure term is `O(q² · δ)` (linear in `δ`, quadratic in `q`):** Better than `CatCrypt-core`'s `q√δ` for small `δ`, worse in `q` than HHM22's `(qD + 1)·δ` when `qG ≫ qD` and `qG²·δ` dominates.
- **`polyBSim` polynomial field size:** `Spec.lean:3470` openly notes `B` evaluates degree-`2(qG + qD)` polynomials over fields of `≥ 2²¹` bits per element (poly-time on paper only; running-time bound is **not** formalized in Lean).
- **Single-key salted FO only:** Requires `salt` inside the ciphertext and hash input (`JointInput`), no multi-key diversification, no AEAD layer, no `U-12`.
- **`DeltaCorrect` and `CollisionBound` are key-averaged max-over-messages:** `CollisionBound` (`SpecM.lean:965`) uses `E_pk[max_{m,m'} Pr_{θ,θ'}[Enc(m;θ) = Enc(m';θ')]] ≤ ε`.
- **Two non-standard expander assumptions in seed model:** `gamgee128_qcca` needs `xofAdv(D_1), xofAdv(D_2) ≪ 2⁻¹²⁸` (since multiplied by `|M| = 2¹²⁸`), documented candidly in `Spec.lean:3465`.
- **Heavy dependencies:** Builds on `cslib-frontier` (Lean `v4.37.0-rc1`); porting its code directly to Xiphos (`v4.35.0`) is impractical, though its **proof patterns** port cleanly.

---

## 4. Concrete Adoptable Techniques for Xiphos

### (a) Hop 1 → 2 (`LiveCapstone.lean`)
1. **Key-averaged `collWeight` replacing worst-case `γ`-spreadness (`CatCrypt-core`, `CollisionWeight.lean:74-224`).**
   - Xiphos's `FixedKeySeededSpreadAssumptionA4` was **disproved** at `pk = ⟨0, 0⟩` (`Kopis/Spread.lean:461`). `CatCrypt-core` faced the exact same degenerate zero-matrix key (`QROM.md` §3) and replaced worst-case `γ`-spreadness with `collWeight` (`E_{pk,sk,m}[Pr_{r,r'}[Enc(pk, m; r) = Enc(pk, m; r')]]`), plus a pure symbolic bound on `Compress` fibers and CBD weights — with **zero** `native_decide`!
   - **Caveat:** `collWeight` bounds the **coin-collision step** (`Game 2 → 2.25` / challenge bit swap), not necessarily `DFMS22` online extraction's worst-case fiber size `Γ` inside `foEncRel`. Still, combining `collWeight` with `AdmissibleKeySeededSpreadAssumptionA4` gives a clean path to remove worst-case `γ`-spreadness from the collision hop and `simCandSsSet` analysis.
2. **Subset-masked resampling triangle (`CatCrypt-core`, `NumericCorrectness.lean:245-282`).**
   - `absDiff_sum_ite_triangle_le` is a ~30-line, completely generic `ENNReal` triangle lemma that resamples only on indices satisfying predicate `p` (e.g., `pkHashNoColl` or `CoinGood`) and charges `1` on `¬p`. It mirrors Xiphos's `honestFullAvg_to_noColl_le` pattern cleanly and generalizes to `CoinGood` (avoiding per-key `∃` hypotheses).
3. **Zhandry polynomial-method + Markov linear-in-`δ` resampling (`gamgee`, `goodCoinsIn`/`goodCoinsOut`).**
   - Provides an alternative to `M-FFP-NG` if we ever want to bypass `RecordedHybridChain` / `StoppingSimLink`, trading `(qD + 1)·δInd` (with HHM22 fixed-candidate premise) for `8(qG + qD + 1)²δ + 8(qG + 1)²δ` (with classical HHK17 key-averaged `DeltaCorrect` premise!).
   - **Important insight for Xiphos!** Notice that Xiphos's `Kopis.DFR` / `UnifiedROM` uses the **key-averaged** `DeltaCorrect` premise, whereas `CanonicalMFfpNgGame` uses the **fixed-candidate** `δInd` premise (flagged as unmatched by Wave 9 auditors!). `gamgee`'s `goodCoinsIn`/`goodCoinsOut` uses **key-averaged `DeltaCorrect`**, directly matching HHK17/Kopis!

### (b) Fable C2 (Table Programming Mismatch) & C3 / Carbon 3.1 (Witness Coupling)
- **Why neither `CatCrypt-core` nor `gamgee` suffers from C2 or C3:** Neither defines a witness struct like `LiveHop12Witness` at all! Both define:
  1. A **single uniform adversary type** (`KEMQAdv` / `QAdvMR` in `CatCrypt-core`; `QAdv` parameterized by a classical `Service` in `gamgee`).
  2. **Explicit game definitions** (`qG0RGame`, `qG1Game`, `qG2Game`, `qG3Game`, `qG4Game`) where every hop operates on the **exact same table distribution** and transforms `A` **constructively** (not existentially).
  3. **Direct universal lemmas** (`∀ A, |Pr[G_i] - Pr[G_{i+1}]| ≤ …`), e.g. `goodCoinsIn`, `goodCoinsOut`, `absDiff_resample_map_le`.
- **Direct lesson for Xiphos:**
  - For **C2**: align every intermediate step of `LiveHop12Witness` onto a consistent table family (never mix `honestGame1Tables` endpoints with `honestGame3Tables` middle steps), or explicitly charge the distinguishing hop between them.
  - For **C3**: eliminate witness-chosen `kdfAlg`/`kdfProj`/`intRealDecap`/`diffRealDecap`/`extSpecs`/`ffpGame` progressively by making each hop a universal theorem over `A` (starting with pinning `ffpGame := CanonicalMFfpNgGame` and adopting `CatCrypt-core`'s `mergeOracle` / `KEMAdvNormalFormMR` style for compiling `A`'s classical rounds into oracle segments, as in `HopDecapsNumericClose.lean`).
  - **Comparator idea (`gamgee`):** Xiphos's `TrustBoundary.lean` + `EndpointCensus.lean` is already strong, and `gamgee`'s `Claims.lean`/`Front.lean` + `lake comparator` pattern is an optional future hardening step (not urgent).

### (c) Non-Degenerate `qD ≥ 1` Witness
- In `CatCrypt-core`, `MLKEM512QROMNumericWitness.lean` instantiates `q = 2³⁰, k = 1` **effortlessly** (zero manual witness construction!) because every hop theorem is universally quantified over `A : KEMQAdv`!
- In `gamgee`, `gamgee128_qcca` holds for arbitrary `qD : ℕ` with zero per-adversary witness.
- **For Xiphos:** A non-degenerate `qD ≥ 1` `LiveHop12Witness` is only hard because `LiveHop12Witness` bundles ~40 fields spanning uncoupled abstractions. Once C2 is fixed and `ffpGame` is pinned to `CanonicalMFfpNgGame` (or once Hop 1→2 is proved via `gamgee`-style `GoodCoinsIn`/`Out` + `H_q` implicit table), `qD ≥ 1` follows immediately from any concrete `InteractiveXiphosQAdv`.

### (d) Replacing the Brute-Force `liveSimOracleFull`
- **Both `CatCrypt-core` and `gamgee` eliminate brute-force `msgEnum × Fin M` search completely!**
- **The exact recipe both use (SXY18 / JZCWM18 + Zhandry 2012 Thm. 6.1):**
  1. Resample `H_FO` to "good coins" (where `Dec(sk, Enc(pk, m; θ)) = m`), making `m ↦ Enc(pk, m; θ)` injective per key.
  2. Replace `H_ss(m, H_ct(ct))` on valid ciphertexts by an independent random table **`H_q(ct)`** (or in Xiphos's multi-key setting, check how `ctX` + `j` interact — under `pkHashNoColl` and non-failing coins, `(j, m) ↦ Enc(pk_j, m; H_FO(m, h_j))` is injective up to cross-key collisions, so `H_q` maps `ctX` directly without enumerating `msgEnum × Fin M`!).
  3. Replace the total random oracle tables (`H_FO`, `H_ss`, `H_KDF`, `H_q`, …) in the final reduction by **Zhandry `2q`-wise independent polynomials** (`polySim` / `polyOracle`, `KWiseUniform`), making the reduction **polynomial-time on paper** with **zero loss in advantage** (`simPerfect_of_kWiseUniform` / `prOut_avg_eq_of_kWise`).
- **Xiphos-specific caveat:** Because Xiphos wraps FO inside `U-12` (`epk, aeadCt, ctX`, checking `extractDiv pt = d_j` and `checkNote ivkC epk pt`), replacing `liveSimOracleFull` with `H_q(ctX)` requires handling **cross-key collisions** (`Enc(pk_i, m_1; r_1) = Enc(pk_j, m_2; r_2)` for `i ≠ j`), which single-key `CatCrypt-core` and `gamgee` do not have. Still, the `H_q` + `polySim` core is **directly applicable** once multi-key collisions are charged (just like Xiphos already charges `pkHashNoColl` and `ctCollTerm`).

---

## 5. Recommendations Table

| # | Idea / Technique | Source | License Compat | Recommendation | Effort & Target |
|---:|---|---|---|---|---|
| 1 | `collWeight` (key-averaged coin-collision weight) replacing worst-case `γ`-spreadness on collision hops | `CatCrypt-core` (`CollisionWeight.lean`) | MIT → MIT/Apache-2.0 (**OK**) | **Adopt now** (design/spec) / port lemma in Wave 11 | Low–Med (~80 lines); directly addresses disproved `FixedKeySeededSpreadAssumptionA4` (`pk = ⟨0,0⟩`) for collision terms |
| 2 | `absDiff_sum_ite_triangle_le` (generic subset-masked resampling triangle) | `CatCrypt-core` (`NumericCorrectness.lean:245`) | MIT → MIT/Apache-2.0 (**OK**) | **Adopt now** (tiny, clean helper) | Very low (~30 lines); useful for `pkHashNoColl` / `CoinGood` resampling |
| 3 | Eliminate `LiveHop12Witness` C2/C3 by universal game-sequence hops (no witness struct) + `CanonicalMFfpNgGame` pinning | Both (`CatCrypt-core`, `gamgee`) | MIT (**OK**) | **Adopt now** (architecture; `qrom-c2c3` already pinning `ffpGame` & fixing C2) | High for full elimination; Medium to pin `ffpGame` + fix C2 |
| 4 | **`H_q(ct)` implicit-key simulator** (SXY18/JZCWM18) replacing brute-force `liveSimOracleFull` (`msgEnum × Fin M`) | Both (`CatCrypt-core` `HopDecaps`, `gamgee` `g3Of`/`g4Of`/`bService`) | MIT (**OK**) | **Defer** to Wave 11 (requires multi-key cross-collision handling + `U-12` AEAD/div check) | High (~400–600 lines); completely removes `hMsgComplete` & unbounded simulator |
| 5 | **Zhandry `2q`-wise independent polynomial oracle simulation** (`simPerfect_of_kWiseUniform` / `PolyOracle`) | Both (`CatCrypt-core` `PolyOracle.lean`, `gamgee` `polyBSim`) | MIT (**OK**) | **Defer** to Wave 11–12 (pairs with #4 to make reductions poly-time on paper) | High (~400 lines; Mathlib Lagrange interpolation already available in `v4.35.0`) |
| 6 | **Linear-in-`δ` good-coin resampling via Zhandry polynomial method + Markov** (`8(qG+qD+1)²δ`, matching key-averaged `DeltaCorrect`) | `gamgee` (`goodCoinsIn`, `goodCoinsOut`) | MIT (**OK**) | **Defer** (high-value alternative if `M-FFP-NG` fixed-candidate vs key-averaged `DeltaCorrect` gap stays open) | High; directly matches Kopis's key-averaged `DeltaCorrect` premise |
| 7 | `KEMAdvNormalFormMR` (compile classical decap rounds into fixed `permRound` + oracle calls) | `CatCrypt-core` (`KEMAdvNormalFormMR.lean`, `HopDecapsNumericClose.lean`) | MIT (**OK**) | **Defer** (clean but tied to density-matrix `QAdvMR` model) | High |
| 8 | `lake comparator` (`Front.lean` / `Claims.lean`) axiom & statement sandbox | `gamgee` (`comparator-*.json`) | MIT (**OK**) | **Defer** (nice defense-in-depth beyond `EndpointCensus.lean`) | Medium |
| 9 | Direct code vendoring / importing `CatCrypt-core` or `gamgee` as Lake deps | Both | MIT (except 3 unrelated `CatCrypt-core` subdirs) | **Incompatible** (toolchain mismatch `v4.35.0` vs `v4.37.0`/`v4.37.0-rc1`, 17 extra deps / `cslib-frontier`, different oracle/game models, and `native_decide` in `CorrectnessCompressed.lean`) | Do not vendor; re-prove small ideas idiomatically in Xiphos |
| 10 | `CorrectnessCompressed.lean`'s `native_decide` pattern | `CatCrypt-core` (`CorrectnessCompressed.lean:661`) | N/A | **Incompatible** (violates Xiphos's `0 +native` policy; use `decide +kernel` as in `MLKEM1024Bounds.lean:122` or symbolic bounds) | Never adopt |

---

## 6. Bottom-Line Takeaway for Wave 10

1. **Immediate signal to `@qrom-c2c3`:** Both external proofs confirm our Wave 10 diagnosis of `LiveHop12Witness` — neither `CatCrypt-core` nor `gamgee` uses an existential witness struct between Hop 1 and Hop 2. Both also show two immediately useful small ideas:
   - `absDiff_sum_ite_triangle_le` (`CatCrypt-core`, ~30 lines, MIT) cleanly handles conditional-mask resampling (only on `pkHashNoColl` / `CoinGood` keys).
   - `collWeight` (`CatCrypt-core`, MIT) is the exact mathematical fix for the degenerate `pk = ⟨0, 0⟩` key counterexample in `FixedKeySeededSpreadAssumptionA4`.
2. **Wave 11 strategic roadmap:** Combining **SXY18/JZCWM18 implicit `H_q(ct)`** + **Zhandry `2q`-wise polynomial simulation** (used by *both* repos!) is the proven path to eliminate `liveSimOracleFull` and `hMsgComplete`. And `gamgee`'s **key-averaged `DeltaCorrect` linear-in-`δ` resampling** is the first machine-checked QROM proof matching HHK17's key-averaged DFR premise (though with `q²·δ` rather than `qD·δ`).
