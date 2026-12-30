# Xiphos in one sitting

Can a wallet rely on this bound? Start by choosing the event you want to bound.

| Event | Read | Limit |
|---|---|---|
| Distinguish two plaintexts | 1–8 | Classical ROM, selective challenge, adaptive queries afterwards |
| Guess which wallet issued a public key | 1, 4, 9–10 | The quantum game gives zero credit on equal master seeds |
| Distinguish two plaintexts with quantum hash access | 1–5, 8, 11–14 | Conditional reduction, schedule fixed before the view |

The checked entry in the local branch `review/human-entry-point` is `Xiphos/ReviewSurface.lean` at `7757c06`, based on `7162cf8`. The blocks below quote the decisive lines of its imported statements or definitions. Find the complete quantifiers by searching the named file under `Xiphos/Review/`. The proofs reuse the original results.

Read `fun x =>` as “given x”, `μ.bind` as “draw from μ and continue”, `∀` as “for every”, `∧` as “and”, and `⨆` as a supremum. A binder like `(hDFR : …)` is a premise the caller supplies. `ℝ≥0∞` permits infinity. Probability gaps use the larger of the two truncated differences.

The short names below live under `Xiphos.Review`. The theorem names remain under `Xiphos.TrustedDefs`. Read `rfl` as a check that the two sides agree by definition.

## Classical confidentiality

### 1. Which parameter set is in the claim?

```lean
example : P768 = xiphos768Params := rfl
```

**Paper.** In `Primitives.lean` the ring has degree 256, q = 2¹³ and p = 2¹⁰. A diversifier takes 11 bytes. The key seed takes 32 bytes.

| Set | Rank ℓ | log₂ T | CBD μ | Public key | Ciphertext |
|---|---:|---:|---:|---:|---:|
| P768 | 3 | 4 | 8 | 992 B | 1,088 B |
| P1024 | 4 | 6 | 6 | 1,312 B | 1,472 B |

**Check.** Compare the [Kopis parameter table](https://c2sp.org/kopis@v1.0.0) with the two records. Recompute 32 + 256ℓ·10/8 and 256(10ℓ + log₂ T)/8. Then check the encoding equations. A sample count can be correct even when the theorem accepts an arbitrary key distribution.

### 2. When does the adversary choose?

```lean
let enc := c.alg.aeadEncrypt k (if b then c.pt1 else c.pt0)
let view : PublicView T M :=
  view c.diversifiers (fun j => c.encodePk (ρ j) (B j)) c.ivkC c.epkStar enc ct
compileCcaGame0 c.alg s matSeed z c.ivkC view.challenge (A.run view)
```

**Paper.** Fix (pt₀, pt₁, j★, epk★). Draw a wallet secret s, master seed, fallback seed z and message m independently. Derive ρⱼ = H_div(master, dⱼ). A receives all M labelled keys, the classical viewing key and the hybrid challenge. Then A can adapt its queries.

**Check.** In `Confidentiality.lean` compare `configuration`, `challenge` and `adversary`. There is no pre-challenge query phase. The bit picks a plaintext for one recipient. The seven hash budgets and decryption budget apply to every view. Independent key sampling needs a separate link to key expansion.

```mermaid
flowchart TD
  fix["Fix recipient, epk and both plaintexts"] --> draw["Sample one wallet and M labelled keys"]
  draw --> view["Give A the keys, classical ivk and challenge"]
  view --> ask{"A chooses a query"}
  ask -->|Hash| hash["Answer from the same tables"]
  ask -->|Decrypt| replay{"Exact challenge triple?"}
  hash --> reply["A receives the reply and may query again"]
  replay -->|Yes| reject["Stage 1 rejection"]
  replay -->|No| tag{"AEAD tag valid?"}
  tag -->|No| reject
  tag -->|Yes| dec{"Re-encryption matches?"}
  dec -->|No| reject
  dec -->|Yes| note["Check note"]
  note -->|Invalid| late["Stage 2 rejection"]
  note -->|Valid| ok["Return note"]
  reject --> reply
  late --> reply
  ok --> reply
  ask -->|Finish| bit["Output a bit"]
```

### 3. What does a decryption query reveal?

```lean
if q = star then respond (next .botStage1)
else decap alg s matSeed z ivkC q >>= fun y => respond (next y)
```

**Paper.** O_Dec compares (epk, C_enc, ct_X) with the entire challenge triple. An exact replay returns ⊥₁. A change to any field reaches decryption. A failed tag or re-encryption gives ⊥₁. A later note failure gives ⊥₂. Success returns the note. Each reply goes back to A.

**Check.** Trace `ROM.decap` on an invalid tag. It issues fallback queries and can return before comparing the reconstructed ciphertext. Experimental U-12 defers note checks. The draft puts them inside the closure. The result equality proves neither constant-time execution nor the treatment of malformed wire data, independent nullifiers or commitments.

### 4. Who sees the seed?

```lean
decisionGap ⟨C.secretDist, fun ρ s => C.roundProd (expand ρ) s⟩ M D
```

**Paper.** `seededGap` compares D(ρ, Round(G(ρ), s)) with D(ρ, U) over M blocks sharing s. D receives the seeds. The separate `matrixGap` test receives only matrices. `sampleGap` compares the output of the seeded secret generator with a specified ideal law.

**Check.** Identify the input to each D in `Primitives.lean`. Replacing a public seed by its expansion changes what D can observe. The definitions give probabilities for individual tests. A query count alone supplies no running-time bound.

### 5. Does the worst key come before averaging?

```lean
∑' s, weight s * ∑' ρ : Fin M → T.Seed, (uniform (Fin M → T.Seed)) ρ *
  ⨆ j : Fin M, ⨆ m : T.Msg, (uniform T.FoRand).toOuterMeasure
    {r | alg.pkeDecrypt s (alg.pkeEncrypt r (alg.derivePk s (ρ j)) m) ≠ m}
```

**Paper.** δ = Eₛ,ρ[maxⱼ,ₘ Prᵣ[Decₛ(Enc(pkⱼ,m,r)) ≠ m]]. The averaging here uses independent public seeds.

**Check.** In `ROM.failure` select j and m after fixing the keys. A small average at a single index or for the challenge alone cannot be substituted. For M = 10⁶ the separate union bounds give 2⁻¹¹⁶ and 2⁻¹⁴⁵ under their premises. The fixed classical results ask for stronger rates.

### 6. What does the generic ROM theorem charge?

```lean
(hDFR : ROM.failure ucfg ucfg.cfg.pke.keyCfg.secretDist ≤ δ_DFR)
(hSpread : ∀ pk m ct,
  (uniform T.FoRand).toOuterMeasure {r | ucfg.cfg.alg.pkeEncrypt r pk m = ct} ≤ γ)
(hAead : ∀ c,
  (uniform T.AeadKey).toOuterMeasure {k | (ucfg.cfg.alg.aeadDecrypt k c).isSome} ≤ ε_aead)
```

**Paper.** Δ = |Pr[G₀ = 1] − Pr[G₁ = 1]|. The generic `xiphos_unified_rom_ind_cca2_u12_prob_le` bounds Δ by 15 computational terms plus the two bits’ statistical costs. γ caps ciphertext point mass. ε bounds acceptance of any fixed AEAD ciphertext under a fresh key.

**Check.** Read `ROM.advantages` once. Six terms have multiplier seven. Six more use different tests. Add one privacy game and two one-ciphertext forgery games. In `forgery` the winning list needs a valid entry different from the challenge. Fresh-key acceptance is a separate premise. The spread premise here ranges over **all** public keys.

### 7. Which numbers bound the whole advantage?

```lean
gap ucfg A ≤ B ∧ success ucfg A ≤ (2 : ℝ≥0∞)⁻¹ + (2 : ℝ≥0∞)⁻¹ * B
```

**Paper.** Write H for a common cap per hash, D for decryption queries, and N for `ROM.tail H D M`. For M = 10⁶ the four classical specializations use

**B = computational terms + 2(1 + 8H)·2⁻ᵉ + N/2²⁵⁶ + 18Dε + (32D + 2H)γ.**

| Set | Fixed e | H = 2⁴⁸, D = 2³² | H = 2⁶⁴, D = 2⁴⁰ |
|---|---:|---:|---:|
| 768 | 136 | 2⁻⁸² | 2⁻⁶⁶ |
| 1024 | 165 | 2⁻¹¹¹ | 2⁻⁹⁵ |

**Check.** The two right columns cover **only** the failure and N terms. The `_of_dfr` forms take e as input. The fixed forms assume δ ≤ 2⁻ᵉ. All four also give sample counts and encoding identities. The ideal ephemeral-secret distribution is a separate field from the encryption equation. Guessing success uses ½ + B/2.

### 8. What does the 242-bit spread result buy?

```lean
ROM.gap ucfg A ≤
  ROM.bound ucfg A qH qD dfrExp ((2 ^ 242 : ℕ) : ℝ≥0∞)⁻¹ ε_aead +
  2 * ((1 + 8 * qH : ℕ) : ℝ≥0∞) * εM +
  ((102 * 10 ^ 6 + 4 * qH + 4 * qD : ℕ) : ℝ≥0∞) * ε₁
```

**Paper.** Use γ = 2⁻²⁴² and pay separately for one bad matrix and any bad matrix among M. For 768 the two costs ε₁ and εM start at 2⁻⁹²³ and 2⁻⁹⁰³. For 1024 they start at 2⁻¹²⁰⁵ and 2⁻¹¹⁸⁵. Each adds its own matrix expansion gap.

**Check.** In `Assumptions.lean` a matrix is admissible when two independent CBD draws collide after multiplication and compression with probability ≤ 2⁻⁵¹². `Spread.lean` assumes a vector point-test gap ≤ 2⁻²⁴³ on admissible generated matrices and an embedding gap ≤ 2⁻²⁵⁶ for every target. Both results retain failure, codec, sampling and AEAD premises.

## Published-key unlinkability

### 9. Can the challenger and both wallets query the same input?

```lean
romGame divs cfg genMat A true ≤
  (2 : ℝ≥0∞)⁻¹ + delta₀ cfg genMat (classicalTest A) + delta₁ cfg genMat (classicalTest A) +
  (2 * (A.q .H_div : ℝ≥0∞) + 1) / Fintype.card T.Seed
```

**Paper.** Let S be the number of master seeds and q the direct H_div query budget. The chance of guessing the issuing wallet is ≤ ½ + Δ₀ + Δ₁ + (2q + 1)/S. Each Δ replaces one wallet’s M + 1 seed-visible blocks.

**Check.** In `Unlinkability.lean` both wallets draw secrets independently. Each list has distinct labels, lists may overlap, and the challenge label is fresh for both. The classical game uses one log even when master seeds coincide. A draft experiment with three pairwise distinct labels adds a condition.

### 10. Do equal seeds count as wins?

```lean
if ms₀ = ms₁ then 0 else if b then p else 1 - p
```

**Paper.** For the quantum game, p is the probability of output one and q counts scheduled H_div queries. The generic theorem gives Pr[correct ∧ ms₀ ≠ ms₁] ≤ ½ + 1/S + 4q/√S + Δ₀ + Δ₁. Equal draws stay in the denominator.

```mermaid
flowchart TD
  split{"Two wallet master seeds"} -->|Equal| equal{"Which game?"}
  split -->|Distinct| two{"Which game?"}
  equal -->|Classical| log["Use one shared random log"]
  equal -->|Quantum| zero["Score zero and keep the draw"]
  two -->|Classical| log
  two -->|Quantum| rows["Program two rows over fixed tables"]
  rows --> win["Score a correct wallet guess"]
  log --> win
```

**Check.** `qromWin` programs two H_div rows over fixed base tables. All other entries stay fixed. In the two Δ terms, `quantumTest` uses unchanged base tables and `classicalTest` starts with an empty log. The schedule precedes the view. At S = 2²⁵⁶, M = 10⁶ and width 256 the sample counts are 768,000,768 and 1,024,001,024. Both specializations quantify over the environment E. To fix actual key laws and codecs, inspect `Kopis/ConcreteConfigs.lean` separately.

## Conditional quantum confidentiality

### 11. Which choices can depend on the transcript?

```lean
def adversary (sched : Fin (qD + 1) → List XiphosOracleId)
    (ψ : PublicView T M → QState (MultiReg (xiphosQDom T) (fun _ => m) W))
```

**Paper.** The schedule consists of qᴅ + 1 fixed lists of hash names separated by measured classical decryption queries. The initial state depends on the view. Unitaries can depend on the view and earlier replies.

**Check.** In `Quantum.lean` compare `sample`, `tables`, `view` and `decap`. Diversification and fallback program whole rows. FO, shared secret and KDF each program one point. Decryption uses those same tables. The six bijections in `codecs` in `ReviewSurface.lean` all use width m. A schedule chosen after seeing the view changes the adversary class.

### 12. Which public keys must satisfy spread?

```lean
(hspreadUnpub : unpublished cfg εSpreadUnpub)
(hspread : published cfg admissiblePk εSpread)
(hbadKey : badKey cfg admissiblePk ≤ εBadKey)
(hdfr : worstKey cfg εDfr)
(hfresh : ∀ c : T.AeadCt, fresh cfg.alg c ≤ εFresh)
```

**Paper.** For each supported secret, message and target ciphertext, unpublished spread averages over (ρ,r). Published spread fixes ρ at a reachable admissible key and averages over r alone. B_bad covers any inadmissible published key.

**Check.** Read `perBit` for the complete cost E_b. It charges B_bad four times per bit and separates challenge failure from 48q_FO²δ. The one-way term vanishes when q_FO + q_ss = 0. Otherwise it uses that bit's success probability under a square root. The two bits need separate accounting. A common one-way budget of 2⁻¹³⁵ at q_FO = q_ss = 2⁶⁴ is a conservative example. That allocation suffices for a total below one if all other terms sum to less than 1 − 1/√2.

### 13. What still has to be shown about failure?

```lean
∀ k : Fin P.n, pmfProb ν (fun ω =>
  kopisNoiseQExceeds P ((pkeNoiseQ P (A ω) (s ω) (u ω) m).coeff k)) ≤ ε
```

**Paper.** For each coordinate k, Pr_ν[noise_k ∉ [−q/4, q/4)] ≤ ε. The composed bounds assume this at message zero for each published index, with ε = 2⁻¹⁴⁴ or 2⁻¹⁷³.

**Check.** `coefficientTail_iff` connects this event to the original linear form. The premise called “independence” compares marginal tails in one direction. Check the actual joint law ν and the separate `hfail` equivalence for every secret, seed, message and coin string. A wiring equation for the first ciphertext vector cannot establish decryption correspondence.

### 14. Where does the quantum reduction stop?

```lean
|game0 cfg A false - game0 cfg A true| ≤
  perBit cfg br A false εSpreadUnpub εSpread εBadKey εDfr εFresh +
  perBit cfg br A true εSpreadUnpub εSpread εBadKey εDfr εFresh +
  (privacy ⟨cfg.alg.aeadEncrypt⟩
    (privacyTest cfg br.encodePk br.encodeCt A)).toReal
```

**Paper.** Δ_Q ≤ E₀ + E₁ + Adv_IND-CPA. The two Kopis results give challenge failure ≤ 2⁻¹³⁶ or 2⁻¹⁶⁵. They use δ = 2⁻¹¹⁶ or 2⁻¹⁴⁵ for expected worst-key failure. Published spread is 2⁻²⁵⁶ + ε_sam. Unpublished spread adds the single-matrix cost from item 8.

**Check.** The caller supplies the bridge, the compressed-vector equation, the restricted vector sampler bound, `hfail`, `hTail0` and fresh-key acceptance. The matrix gaps, one-way, sampler, decision and AEAD terms remain. No total numerical security level follows from the exponents alone.

## When to leave this guide

Use `docs/wave14-status.md` if the wallet needs adaptive challenge selection, a standalone KEM, recipient anonymity, a shared quantum table, adaptive scheduling, private coins or wire-level replay. These are separate results with their own restrictions. For batch processing, compiled timing and differential tests, use the parent walkthrough’s R-07, R-33 and R-08. Those checks address different claims.
