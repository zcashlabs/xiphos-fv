module

public import Xiphos.Kopis.Ring

@[expose] public section

/-!
# Kopis IND-CPA public-key encryption and exact correctness

This module formalizes the Kopis PKE scheme (`PkePublicKey`, `PkeCiphertext`,
`pkeKeyGenFromSamples`, `pkeEncryptFromNonce`, `pkeDecrypt`, and seed-parameterized wrappers
`KopisSamplers`, `pkeDerivePublicKey`, `pkeEncrypt`) matching `vendor/kopis/src/pke.rs` and
`docs/draft-str4d-xiphos.md`.

## What is here

* `PkePublicKey` and `PkeCiphertext`: algebraic public-key `(A, b)` and ciphertext `(b', cm)`
  structures over an arbitrary `P : XiphosParams`.
* `pkeKeyGenFromSamples`, `pkeEncryptFromNonce`, `pkeDecrypt`: deterministic PKE operations taking
  sampled `(A, s, s')` directly so noise analysis is purely algebraic.
* `KopisSamplers`, `pkeDerivePublicKey`, `pkeEncrypt`: seed-parameterized wrappers connecting the
  algebraic PKE to abstract `GenMat` and `GenSecret` samplers.
* `pkeInnerNoiseQ`, `pkeCiphertextNoiseP`, `pkeNoiseQ`, `pkeNoiseP`: exact deterministic integer
  noise polynomials in `ℤ[X] / (X^n + 1)` satisfying
  `pkeNoiseQ = 2 ^ (logQ - logP) * pkeNoiseP` (`pkeNoiseQ_eq_shift_mul_pkeNoiseP`).
* **Exact Kopis PKE correctness** (`pkeDecrypt_pkeEncrypt_eq_of_noiseP_bounds`,
  `pkeDecrypt_pkeEncrypt_eq_of_abs_noiseP_lt`, `pkeDecrypt_pkeEncrypt_eq_of_noiseQ_bounds`,
  `pkeDecrypt_pkeEncrypt_eq_of_abs_noiseQ_lt`, and the seed-parameterized
  `pkeDecrypt_pkeEncrypt_seed_eq`): whenever every coefficient of `pkeNoiseP` lies in `[-p/4, p/4)`
  (equivalently `pkeNoiseQ` lies in `[-q/4, q/4)`), `pkeDecrypt` recovers `m` exactly.
* `pkeDecrypt_pkeEncrypt_zero_secrets`: unconditional satisfiability witness showing the noise
  precondition is non-vacuous for every `XiphosParams`.

## Scope and modeling boundary

This module models the algebraic ring operations of Kopis PKE directly over `ZMod (2^k)[X]/(X^n+1)`
and proves exact decryption correctness conditional on the deterministic noise bound. Serialization
byte-packing (`serialize_vec`/`deserialize_vec`) and the probabilistic decryption failure rate
(`DFR`) over CBD-sampled secrets are outside this file's scope.
-/

namespace Xiphos.Kopis

open scoped BigOperators

/-! ## Kopis PKE data structures and operations -/

/-- Algebraic Kopis PKE public key `(A, b)` with `A ∈ R_q^{ℓ×ℓ}` and `b ∈ R_p^ℓ`, matching
`PkePublicKey` in `vendor/kopis/src/pke.rs` (after expanding `mat_seed` via `GenMat`). -/
structure PkePublicKey (P : XiphosParams) where
  /-- Public matrix `A = GenMat(mat_seed)` in `R_q^{ℓ×ℓ}`. -/
  matA : MatR (ZMod P.q) P.n P.ℓ
  /-- Compressed public vector `b = CompressToR10(Aᵀ * s)` in `R_p^ℓ`. -/
  vecB : VecR (ZMod P.p) P.n P.ℓ

/-- Algebraic Kopis PKE ciphertext `(b', cm)` with `b' ∈ R_p^ℓ` and `cm ∈ R_T`, matching the
deserialized ciphertext components of `PkeEncrypt` / `PkeDecrypt` in `vendor/kopis/src/pke.rs`. -/
structure PkeCiphertext (P : XiphosParams) where
  /-- Compressed ciphertext vector `b' = CompressToR10(A * s')` in `R_p^ℓ`. -/
  vecBPrime : VecR (ZMod P.p) P.n P.ℓ
  /-- Compressed message polynomial `cm = CompressToRt(v' - (m << (logP - 1)))` in `R_T`. -/
  cm : PolyT P

/-- Derive a Kopis PKE public key from a matrix `A ∈ R_q^{ℓ×ℓ}` and secret vector `s ∈ R_q^ℓ`:
`b = CompressToR10(Aᵀ * s)`. -/
def pkeKeyGenFromSamples (P : XiphosParams)
    (A : MatR (ZMod P.q) P.n P.ℓ) (s : VecR (ZMod P.q) P.n P.ℓ) : PkePublicKey P where
  matA := A
  vecB := compressToR10 P (matVecMul (matTranspose A) s)

/-- Encrypt message polynomial `m ∈ R_2` under `pk` using ephemeral secret vector `s' ∈ R_q^ℓ`,
matching `PkeEncrypt` in `vendor/kopis/src/pke.rs`. -/
def pkeEncryptFromNonce (P : XiphosParams) (pk : PkePublicKey P) (m : Poly2 P)
    (s' : VecR (ZMod P.q) P.n P.ℓ) : PkeCiphertext P :=
  let b' := compressToR10 P (matVecMul pk.matA s')
  let v' := vecDot pk.vecB (vecMap (castQP P) s')
  let cm := compressToRT P (v' - encodeMsgPoly P m)
  { vecBPrime := b', cm := cm }

/-- Decrypt ciphertext `ct` using secret vector `s ∈ R_q^ℓ`, matching `PkeDecrypt` in
`vendor/kopis/src/pke.rs` and `XiphosPkeDecrypt` in `docs/draft-str4d-xiphos.md`. -/
def pkeDecrypt (P : XiphosParams) (s : VecR (ZMod P.q) P.n P.ℓ) (ct : PkeCiphertext P) :
    Poly2 P :=
  let v := vecDot ct.vecBPrime (vecMap (castQP P) s)
  let cmP := shiftLeftFromTPoly P ct.cm
  decodeMsgPoly P (v - cmP)

/-- Abstract sampling interface `(GenMat, GenSecret)` mapping seeds into Kopis matrices and secret
vectors. -/
structure KopisSamplers (P : XiphosParams) (Seed : Type*) where
  /-- Matrix expansion `GenMat : Seed → R_q^{ℓ×ℓ}`. -/
  genMat : Seed → MatR (ZMod P.q) P.n P.ℓ
  /-- Secret vector expansion `GenSecret : Seed → R_q^ℓ`. -/
  genSecret : Seed → VecR (ZMod P.q) P.n P.ℓ

/-- Seed-parameterized public-key derivation `GenMat(matSeed)` followed by
`CompressToR10(Aᵀ * s)`, matching `XiphosDerivePublicKey` in `docs/draft-str4d-xiphos.md`. -/
def pkeDerivePublicKey (P : XiphosParams) {Seed : Type*} (S : KopisSamplers P Seed)
    (s : VecR (ZMod P.q) P.n P.ℓ) (matSeed : Seed) : PkePublicKey P :=
  pkeKeyGenFromSamples P (S.genMat matSeed) s

/-- Seed-parameterized Kopis PKE encryption `PkeEncrypt(encSeed, pk, m)`. -/
def pkeEncrypt (P : XiphosParams) {Seed : Type*} (S : KopisSamplers P Seed)
    (pk : PkePublicKey P) (m : Poly2 P) (encSeed : Seed) : PkeCiphertext P :=
  pkeEncryptFromNonce P pk m (S.genSecret encSeed)

/-! ## Deterministic PKE noise decomposition -/

/-- Exact integer LWR rounding-difference polynomial `e_{b'} ⋅ s - e_b ⋅ s'` in `ℤ[X] / (X^n + 1)`,
where `e_b` and `e_{b'}` are the `CompressToR10` rounding errors and `s`, `s'` are lifted via
centered integer representatives. -/
def pkeInnerNoiseQ (P : XiphosParams)
    (A : MatR (ZMod P.q) P.n P.ℓ) (s s' : VecR (ZMod P.q) P.n P.ℓ) : PolyZ P.n :=
  vecDot (compressToR10ErrVec P (matVecMul A s')) (vecMap centeredVal s) -
    vecDot (compressToR10ErrVec P (matVecMul (matTranspose A) s)) (vecMap centeredVal s')

/-- Exact integer ciphertext-compression error polynomial `e_cm` in `ℤ[X] / (X^n + 1)` from
`CompressToRt(v' - (m << (logP - 1)))`. -/
def pkeCiphertextNoiseP (P : XiphosParams)
    (A : MatR (ZMod P.q) P.n P.ℓ) (s s' : VecR (ZMod P.q) P.n P.ℓ) (m : Poly2 P) : PolyZ P.n :=
  let b := compressToR10 P (matVecMul (matTranspose A) s)
  let v' := vecDot b (vecMap (castQP P) s')
  compressToRTErrPoly P (v' - encodeMsgPoly P m)

/-- Exact total PKE noise polynomial in `R_q` scale:
`pkeNoiseQ = (e_{b'} ⋅ s - e_b ⋅ s') + 2 ^ (logQ - logP) * e_cm`. -/
def pkeNoiseQ (P : XiphosParams)
    (A : MatR (ZMod P.q) P.n P.ℓ) (s s' : VecR (ZMod P.q) P.n P.ℓ) (m : Poly2 P) : PolyZ P.n :=
  ⟨fun k =>
    (pkeInnerNoiseQ P A s s').coeff k +
      ((2 ^ P.shiftQP : ℕ) : ℤ) * (pkeCiphertextNoiseP P A s s' m).coeff k⟩

/-- Exact total PKE noise polynomial in `R_p` scale:
`pkeNoiseP = (e_{b'} ⋅ s - e_b ⋅ s') / 2 ^ (logQ - logP) + e_cm`. -/
def pkeNoiseP (P : XiphosParams)
    (A : MatR (ZMod P.q) P.n P.ℓ) (s s' : VecR (ZMod P.q) P.n P.ℓ) (m : Poly2 P) : PolyZ P.n :=
  ⟨fun k =>
    (pkeInnerNoiseQ P A s s').coeff k / ((2 ^ P.shiftQP : ℕ) : ℤ) +
      (pkeCiphertextNoiseP P A s s' m).coeff k⟩

/-- Lifting `vecMap centeredVal u` back to `ZMod P.q` recovers `u`. -/
private theorem vecMap_intCast_centeredVal (P : XiphosParams) (u : VecR (ZMod P.q) P.n P.ℓ) :
    vecMap (Int.cast : ℤ → ZMod P.q) (vecMap centeredVal u) = u := by
  funext i
  ext k
  exact intCast_centeredVal ((u i).coeff k)

/-- **Exact `R_q` inner-product cancellation.** Scaling `v - v'` from `R_p` to `R_q` by
`2 ^ (logQ - logP)` cancels the `sᵀ * A * s'` term via `vecDot_matVecMul_comm` and equals
`pkeInnerNoiseQ` reduced modulo `q`. -/
theorem scaleUpPoly_v_sub_vPrime (P : XiphosParams)
    (A : MatR (ZMod P.q) P.n P.ℓ) (s s' : VecR (ZMod P.q) P.n P.ℓ) :
    let b := compressToR10 P (matVecMul (matTranspose A) s)
    let b' := compressToR10 P (matVecMul A s')
    let v := vecDot b' (vecMap (castQP P) s)
    let v' := vecDot b (vecMap (castQP P) s')
    scaleUpPoly P (v - v') = (pkeInnerNoiseQ P A s s').map (Int.cast : ℤ → ZMod P.q) := by
  intro b b' v v'
  -- Lift `v` and `v'` into `R_q` and substitute `scaleUpVec_compressToR10`.
  have hv : scaleUpPoly P v =
      vecDot (matVecMul A s') s +
        vecDot (vecMap (Int.cast : ℤ → ZMod P.q) (compressToR10ErrVec P (matVecMul A s'))) s := by
    dsimp only [v, b']
    rw [scaleUpPoly_vecDot_castQP, scaleUpVec_compressToR10, vecDot_add_left]
  have hv' : scaleUpPoly P v' =
      vecDot (matVecMul (matTranspose A) s) s' +
        vecDot (vecMap (Int.cast : ℤ → ZMod P.q)
          (compressToR10ErrVec P (matVecMul (matTranspose A) s))) s' := by
    dsimp only [v', b]
    rw [scaleUpPoly_vecDot_castQP, scaleUpVec_compressToR10, vecDot_add_left]
  -- Cancel `(A * s') ⋅ s` against `(Aᵀ * s) ⋅ s'` and rewrite the error difference as a ring-hom
  -- image of `pkeInnerNoiseQ`.
  rw [scaleUpPoly_sub, hv, hv', vecDot_matVecMul_comm A s s', add_sub_add_left_eq_sub]
  unfold pkeInnerNoiseQ
  have hcast : ∀ (f g : PolyZ P.n),
      (f - g).map (Int.cast : ℤ → ZMod P.q) =
        f.map (Int.cast : ℤ → ZMod P.q) - g.map (Int.cast : ℤ → ZMod P.q) := by
    intro f g; ext k; simp
  rw [hcast]
  have hdot : ∀ (e : VecR ℤ P.n P.ℓ) (u : VecR (ZMod P.q) P.n P.ℓ),
      (vecDot e (vecMap centeredVal u)).map (Int.cast : ℤ → ZMod P.q) =
        vecDot (vecMap (Int.cast : ℤ → ZMod P.q) e) u := by
    intro e u
    have := vecDot_map (Int.castRingHom (ZMod P.q)) e (vecMap centeredVal u)
    simpa [vecMap_intCast_centeredVal] using this
  rw [hdot, hdot]

/-- Every coefficient of `pkeInnerNoiseQ` is exactly divisible by `2 ^ (logQ - logP)` in `ℤ`.

This holds because `pkeInnerNoiseQ ≡ 2^shiftQP * (v - v') (mod 2^shiftQP * p)`. -/
theorem shiftQP_dvd_pkeInnerNoiseQ (P : XiphosParams)
    (A : MatR (ZMod P.q) P.n P.ℓ) (s s' : VecR (ZMod P.q) P.n P.ℓ) (k : Fin P.n) :
    ((2 ^ P.shiftQP : ℕ) : ℤ) ∣ (pkeInnerNoiseQ P A s s').coeff k := by
  let b := compressToR10 P (matVecMul (matTranspose A) s)
  let b' := compressToR10 P (matVecMul A s')
  let v := vecDot b' (vecMap (castQP P) s)
  let v' := vecDot b (vecMap (castQP P) s')
  have hq := congrArg (fun f : PolyQ P => f.coeff k) (scaleUpPoly_v_sub_vPrime P A s s')
  change scaleUpCoeff P ((v - v').coeff k) = ((pkeInnerNoiseQ P A s s').coeff k : ZMod P.q) at hq
  unfold scaleUpCoeff at hq
  -- Equality in `ZMod P.q` means `P.q` divides the integer difference, and `2^shiftQP ∣ P.q`.
  have hsub : (((pkeInnerNoiseQ P A s s').coeff k -
      ((2 ^ P.shiftQP * ((v - v').coeff k).val : ℕ) : ℤ) : ℤ) : ZMod P.q) = 0 := by
    rw [Int.cast_sub, Int.cast_natCast, ← hq, sub_self]
  have hdvdQ : (P.q : ℤ) ∣
      (pkeInnerNoiseQ P A s s').coeff k -
        ((2 ^ P.shiftQP * ((v - v').coeff k).val : ℕ) : ℤ) :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ P.q).mp hsub
  have hdvdShiftQ : ((2 ^ P.shiftQP : ℕ) : ℤ) ∣ (P.q : ℤ) := by
    refine ⟨(P.p : ℤ), ?_⟩
    exact_mod_cast P.q_eq_shift_mul_p
  have hdvdDiff : ((2 ^ P.shiftQP : ℕ) : ℤ) ∣
      (pkeInnerNoiseQ P A s s').coeff k -
        ((2 ^ P.shiftQP * ((v - v').coeff k).val : ℕ) : ℤ) :=
    dvd_trans hdvdShiftQ hdvdQ
  have hdvdTerm : ((2 ^ P.shiftQP : ℕ) : ℤ) ∣
      ((2 ^ P.shiftQP * ((v - v').coeff k).val : ℕ) : ℤ) := by
    refine ⟨(((v - v').coeff k).val : ℤ), ?_⟩
    exact_mod_cast rfl
  have hadd := dvd_add hdvdDiff hdvdTerm
  simpa only [sub_add_cancel] using hadd

/-- **Exact scaling identity between `R_q` and `R_p` PKE noise:**
`pkeNoiseQ = 2 ^ (logQ - logP) * pkeNoiseP` coefficient-wise in `ℤ`. -/
theorem pkeNoiseQ_eq_shift_mul_pkeNoiseP (P : XiphosParams)
    (A : MatR (ZMod P.q) P.n P.ℓ) (s s' : VecR (ZMod P.q) P.n P.ℓ) (m : Poly2 P)
    (k : Fin P.n) :
    (pkeNoiseQ P A s s' m).coeff k =
      ((2 ^ P.shiftQP : ℕ) : ℤ) * (pkeNoiseP P A s s' m).coeff k := by
  unfold pkeNoiseQ pkeNoiseP
  dsimp only
  rw [mul_add, Int.mul_ediv_cancel' (shiftQP_dvd_pkeInnerNoiseQ P A s s' k)]

/-- Reducing `(pkeInnerNoiseQ / 2^shiftQP)` modulo `p` recovers `v - v'` in `R_p`. -/
theorem v_sub_vPrime_coeff_eq (P : XiphosParams)
    (A : MatR (ZMod P.q) P.n P.ℓ) (s s' : VecR (ZMod P.q) P.n P.ℓ) (k : Fin P.n) :
    let b := compressToR10 P (matVecMul (matTranspose A) s)
    let b' := compressToR10 P (matVecMul A s')
    let v := vecDot b' (vecMap (castQP P) s)
    let v' := vecDot b (vecMap (castQP P) s')
    (v - v').coeff k =
      (((pkeInnerNoiseQ P A s s').coeff k / ((2 ^ P.shiftQP : ℕ) : ℤ) : ℤ) : ZMod P.p) := by
  intro b b' v v'
  apply scaleUpCoeff_injective P
  rw [scaleUpCoeff_intCast]
  have hdvd := shiftQP_dvd_pkeInnerNoiseQ P A s s' k
  have hmul : (((2 ^ P.shiftQP : ℕ) : ZMod P.q) *
      (((pkeInnerNoiseQ P A s s').coeff k / ((2 ^ P.shiftQP : ℕ) : ℤ) : ℤ) : ZMod P.q)) =
      ((pkeInnerNoiseQ P A s s').coeff k : ZMod P.q) := by
    rw [← Int.cast_natCast (R := ZMod P.q), ← Int.cast_mul, Int.mul_ediv_cancel' hdvd]
  rw [hmul]
  exact congrArg (fun f : PolyQ P => f.coeff k) (scaleUpPoly_v_sub_vPrime P A s s')

/-- **Exact decryption pre-shift identity.** Adding `h₂` to the decrypted polynomial `v - cm10`
equals `(m << (logP - 1)) + p/4 + pkeNoiseP` in `ZMod P.p`. -/
theorem decrypt_add_h2_eq (P : XiphosParams)
    (A : MatR (ZMod P.q) P.n P.ℓ) (s s' : VecR (ZMod P.q) P.n P.ℓ) (m : Poly2 P)
    (k : Fin P.n) :
    let pk := pkeKeyGenFromSamples P A s
    let ct := pkeEncryptFromNonce P pk m s'
    let v := vecDot ct.vecBPrime (vecMap (castQP P) s)
    let cmP := shiftLeftFromTPoly P ct.cm
    (v - cmP).coeff k + (P.h2 : ZMod P.p) =
      encodeMsgCoeff P (m.coeff k) + ((2 ^ (P.logP - 2) : ℕ) : ZMod P.p) +
        ((pkeNoiseP P A s s' m).coeff k : ZMod P.p) := by
  intro pk ct v cmP
  let b := compressToR10 P (matVecMul (matTranspose A) s)
  let v' := vecDot b (vecMap (castQP P) s')
  have hcm : cmP.coeff k =
      (v'.coeff k - encodeMsgCoeff P (m.coeff k)) + (P.h1 : ZMod P.p) -
        ((2 ^ (P.shiftPT - 1) : ℕ) : ZMod P.p) -
        ((pkeCiphertextNoiseP P A s s' m).coeff k : ZMod P.p) := by
    rw [Nat.cast_pow, Nat.cast_ofNat]
    exact shiftLeftFromT_compressToRTCoeff P ((v' - encodeMsgPoly P m).coeff k)
  have hdiff : v.coeff k - v'.coeff k =
      (((pkeInnerNoiseQ P A s s').coeff k / ((2 ^ P.shiftQP : ℕ) : ℤ) : ℤ) : ZMod P.p) :=
    v_sub_vPrime_coeff_eq P A s s' k
  have hnoise : ((pkeNoiseP P A s s' m).coeff k : ZMod P.p) =
      (((pkeInnerNoiseQ P A s s').coeff k / ((2 ^ P.shiftQP : ℕ) : ℤ) : ℤ) : ZMod P.p) +
        ((pkeCiphertextNoiseP P A s s' m).coeff k : ZMod P.p) := by
    unfold pkeNoiseP
    exact Int.cast_add _ _
  rw [Poly.sub_coeff, hcm, h2_cast_eq P, hnoise, ← hdiff]
  -- Cancel `+ h1`, `- h1`, `+ 2^(shiftPT - 1)`, and `- 2^(shiftPT - 1)` in `ZMod p`.
  set a := v.coeff k
  set c := v'.coeff k
  set mc := encodeMsgCoeff P (m.coeff k)
  set H1 := (P.h1 : ZMod P.p)
  set S := ((2 ^ (P.shiftPT - 1) : ℕ) : ZMod P.p)
  set E := ((pkeCiphertextNoiseP P A s s' m).coeff k : ZMod P.p)
  set Q := ((2 ^ (P.logP - 2) : ℕ) : ZMod P.p)
  calc
    a - (c - mc + H1 - S - E) + (Q - S + H1)
        = (a + -c + mc + -H1 + S + E) + (Q + -S + H1) := by
          simp only [sub_eq_add_neg, neg_add, neg_neg, add_assoc]
    _ = (mc + Q + (a + -c + E)) + ((S + -S) + (-H1 + H1)) := by ac_rfl
    _ = mc + Q + (a - c + E) := by
          simp only [add_neg_cancel, neg_add_cancel, add_zero, sub_eq_add_neg]

/-! ## Kopis PKE correctness theorems -/

/-- **Kopis PKE correctness (sharp `R_p` noise threshold).** Whenever every coefficient of
`pkeNoiseP` lies in `[-p/4, p/4)`, `pkeDecrypt` recovers the encrypted message `m` exactly. -/
theorem pkeDecrypt_pkeEncrypt_eq_of_noiseP_bounds (P : XiphosParams)
    (A : MatR (ZMod P.q) P.n P.ℓ) (s s' : VecR (ZMod P.q) P.n P.ℓ) (m : Poly2 P)
    (hbounds : ∀ k : Fin P.n,
      -((P.p / 4 : ℕ) : ℤ) ≤ (pkeNoiseP P A s s' m).coeff k ∧
        (pkeNoiseP P A s s' m).coeff k < ((P.p / 4 : ℕ) : ℤ)) :
    pkeDecrypt P s (pkeEncryptFromNonce P (pkeKeyGenFromSamples P A s) m s') = m := by
  have hquarter : P.p / 4 = 2 ^ (P.logP - 2) := by
    rw [P.p_eq_four_mul_quarter, Nat.mul_div_right _ (by omega)]
  ext k
  have ⟨hlo, hhi⟩ := hbounds k
  rw [hquarter] at hlo hhi
  exact decodeMsgCoeff_eq_of_bounds P _ (m.coeff k) ((pkeNoiseP P A s s' m).coeff k)
    (decrypt_add_h2_eq P A s s' m k) hlo hhi

/-- **Kopis PKE correctness (symmetric `R_p` noise threshold).** Whenever every coefficient of
`pkeNoiseP` satisfies `|err_p k| < p / 4`, `pkeDecrypt` recovers `m` exactly. -/
theorem pkeDecrypt_pkeEncrypt_eq_of_abs_noiseP_lt (P : XiphosParams)
    (A : MatR (ZMod P.q) P.n P.ℓ) (s s' : VecR (ZMod P.q) P.n P.ℓ) (m : Poly2 P)
    (hbound : ∀ k : Fin P.n, |(pkeNoiseP P A s s' m).coeff k| < ((P.p / 4 : ℕ) : ℤ)) :
    pkeDecrypt P s (pkeEncryptFromNonce P (pkeKeyGenFromSamples P A s) m s') = m := by
  apply pkeDecrypt_pkeEncrypt_eq_of_noiseP_bounds P A s s' m
  intro k
  have ⟨hlo, hhi⟩ := abs_lt.mp (hbound k)
  exact ⟨le_of_lt hlo, hhi⟩

/-- **Kopis PKE correctness (sharp `R_q` noise threshold).** Whenever every coefficient of
`pkeNoiseQ = (e_{b'} ⋅ s - e_b ⋅ s') + 2^(logQ - logP) * e_cm` lies in `[-q/4, q/4)`,
`pkeDecrypt` recovers `m` exactly. -/
theorem pkeDecrypt_pkeEncrypt_eq_of_noiseQ_bounds (P : XiphosParams)
    (A : MatR (ZMod P.q) P.n P.ℓ) (s s' : VecR (ZMod P.q) P.n P.ℓ) (m : Poly2 P)
    (hbounds : ∀ k : Fin P.n,
      -((P.q / 4 : ℕ) : ℤ) ≤ (pkeNoiseQ P A s s' m).coeff k ∧
        (pkeNoiseQ P A s s' m).coeff k < ((P.q / 4 : ℕ) : ℤ)) :
    pkeDecrypt P s (pkeEncryptFromNonce P (pkeKeyGenFromSamples P A s) m s') = m := by
  apply pkeDecrypt_pkeEncrypt_eq_of_noiseP_bounds P A s s' m
  have hq4 : P.q / 4 = 2 ^ P.shiftQP * (P.p / 4) := by
    have hp4 : P.p = 4 * (P.p / 4) := by
      rw [P.p_eq_four_mul_quarter, Nat.mul_div_right _ (by omega)]
    calc
      P.q / 4 = (2 ^ P.shiftQP * (4 * (P.p / 4))) / 4 := by
        rw [P.q_eq_shift_mul_p, ← hp4]
      _ = (4 * (2 ^ P.shiftQP * (P.p / 4))) / 4 := by
        rw [← Nat.mul_assoc, Nat.mul_comm (2 ^ P.shiftQP) 4, Nat.mul_assoc]
      _ = 2 ^ P.shiftQP * (P.p / 4) := Nat.mul_div_right _ (by omega)
  have hshiftPos : (0 : ℤ) < ((2 ^ P.shiftQP : ℕ) : ℤ) := by
    exact_mod_cast Nat.two_pow_pos P.shiftQP
  intro k
  have ⟨hlo, hhi⟩ := hbounds k
  rw [pkeNoiseQ_eq_shift_mul_pkeNoiseP, hq4, Nat.cast_mul] at hlo hhi
  constructor
  · have hlo' : ((2 ^ P.shiftQP : ℕ) : ℤ) * -((P.p / 4 : ℕ) : ℤ) ≤
        ((2 ^ P.shiftQP : ℕ) : ℤ) * (pkeNoiseP P A s s' m).coeff k := by
      simpa only [mul_neg] using hlo
    exact le_of_mul_le_mul_left hlo' hshiftPos
  · exact lt_of_mul_lt_mul_left hhi (le_of_lt hshiftPos)

/-- **Kopis PKE correctness (symmetric `R_q` noise threshold).** Whenever every coefficient of
`pkeNoiseQ` satisfies `|pkeNoiseQ ... k| < q / 4`, `pkeDecrypt` recovers `m` exactly. -/
theorem pkeDecrypt_pkeEncrypt_eq_of_abs_noiseQ_lt (P : XiphosParams)
    (A : MatR (ZMod P.q) P.n P.ℓ) (s s' : VecR (ZMod P.q) P.n P.ℓ) (m : Poly2 P)
    (hbound : ∀ k : Fin P.n, |(pkeNoiseQ P A s s' m).coeff k| < ((P.q / 4 : ℕ) : ℤ)) :
    pkeDecrypt P s (pkeEncryptFromNonce P (pkeKeyGenFromSamples P A s) m s') = m := by
  apply pkeDecrypt_pkeEncrypt_eq_of_noiseQ_bounds P A s s' m
  intro k
  have ⟨hlo, hhi⟩ := abs_lt.mp (hbound k)
  exact ⟨le_of_lt hlo, hhi⟩

/-- **Seed-parameterized Kopis PKE correctness.** Specializes
`pkeDecrypt_pkeEncrypt_eq_of_abs_noiseQ_lt` to `KopisSamplers`, `pkeDerivePublicKey`, and
`pkeEncrypt`. -/
theorem pkeDecrypt_pkeEncrypt_seed_eq (P : XiphosParams) {Seed : Type*}
    (S : KopisSamplers P Seed) (s : VecR (ZMod P.q) P.n P.ℓ)
    (matSeed encSeed : Seed) (m : Poly2 P)
    (hbound : ∀ k : Fin P.n,
      |(pkeNoiseQ P (S.genMat matSeed) s (S.genSecret encSeed) m).coeff k| <
        ((P.q / 4 : ℕ) : ℤ)) :
    pkeDecrypt P s (pkeEncrypt P S (pkeDerivePublicKey P S s matSeed) m encSeed) = m :=
  pkeDecrypt_pkeEncrypt_eq_of_abs_noiseQ_lt P (S.genMat matSeed) s (S.genSecret encSeed) m hbound

/-! ## Non-vacuity witness for the noise precondition -/

/-- When both secret vectors are zero, the inner LWR noise vanishes identically. -/
theorem pkeInnerNoiseQ_zero (P : XiphosParams) (A : MatR (ZMod P.q) P.n P.ℓ) :
    pkeInnerNoiseQ P A (fun _ => 0) (fun _ => 0) = 0 := by
  have hcz : vecMap centeredVal (fun _ : Fin P.ℓ => (0 : PolyQ P)) = (fun _ => 0) := by
    funext i
    ext k
    simp [vecMap, centeredVal]
  unfold pkeInnerNoiseQ
  rw [hcz]
  unfold vecDot
  simp

/-- **Satisfiability witness for Kopis PKE correctness.** With zero secret vectors, the sharp
`R_p` noise bound holds unconditionally for every `XiphosParams`, matrix `A`, and message `m`,
so `pkeDecrypt` recovers `m` without extra hypotheses. -/
theorem pkeDecrypt_pkeEncrypt_zero_secrets (P : XiphosParams)
    (A : MatR (ZMod P.q) P.n P.ℓ) (m : Poly2 P) :
    pkeDecrypt P (fun _ => 0)
      (pkeEncryptFromNonce P (pkeKeyGenFromSamples P A (fun _ => 0)) m (fun _ => 0)) = m := by
  apply pkeDecrypt_pkeEncrypt_eq_of_noiseP_bounds
  have hquarter : P.p / 4 = 2 ^ (P.logP - 2) := by
    rw [P.p_eq_four_mul_quarter, Nat.mul_div_right _ (by omega)]
  have hle : (2 ^ (P.shiftPT - 1) : ℤ) ≤ ((2 ^ (P.logP - 2) : ℕ) : ℤ) := by
    exact_mod_cast P.half_shiftPT_le_quarter_p
  intro k
  rw [hquarter]
  unfold pkeNoiseP
  rw [pkeInnerNoiseQ_zero]
  simp only [Poly.zero_coeff, Int.zero_ediv, zero_add]
  unfold pkeCiphertextNoiseP compressToRTErrPoly
  simp only [Poly.map_coeff]
  have ⟨hlo, hhi⟩ := compressToRTErr_bounds P
    ((vecDot (compressToR10 P (matVecMul (matTranspose A) (fun _ => 0)))
      (vecMap (castQP P) (fun _ => 0)) - encodeMsgPoly P m).coeff k)
  exact ⟨by omega, by omega⟩

end Xiphos.Kopis
