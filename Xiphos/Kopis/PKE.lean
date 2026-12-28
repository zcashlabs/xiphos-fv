module

public import Xiphos.Kopis.Ring

@[expose] public section

/-!
# Kopis IND-CPA public-key encryption and exact correctness

Formalizes algebraic Kopis PKE matching `vendor/kopis/src/pke.rs`: data structures, exact noise
decomposition (`pkeNoiseQ = 2 ^ (logQ - logP) * pkeNoiseP`), correctness under sharp `[-p/4, p/4)`
and `[-q/4, q/4)` bounds, and the zero-secret non-vacuity witness.
-/

namespace Xiphos.Kopis

open scoped BigOperators

section PkeDefs
variable (P : XiphosParams)

/-- Algebraic Kopis PKE public key `(A, b)` with `A ∈ R_q^{ℓ×ℓ}` and `b ∈ R_p^ℓ`. -/
structure PkePublicKey where
  /-- Public matrix `A = GenMat(mat_seed)` in `R_q^{ℓ×ℓ}`. -/ matA : MatR (ZMod P.q) P.n P.ℓ
  /-- Compressed public vector `b = CompressToR10(Aᵀ * s)` in `R_p^ℓ`. -/ vecB : VecR (ZMod P.p) P.n P.ℓ

/-- Algebraic Kopis PKE ciphertext `(b', cm)` with `b' ∈ R_p^ℓ` and `cm ∈ R_T`. -/
structure PkeCiphertext where
  /-- Compressed ciphertext vector `b' = CompressToR10(A * s')` in `R_p^ℓ`. -/ vecBPrime : VecR (ZMod P.p) P.n P.ℓ
  /-- Compressed message polynomial `cm = CompressToRt(v' - (m << (logP - 1)))` in `R_T`. -/ cm : PolyT P

/-- Derive a Kopis PKE public key from `(A, s)`: `b = CompressToR10(Aᵀ * s)`. -/
def pkeKeyGenFromSamples (A : MatR (ZMod P.q) P.n P.ℓ) (s : VecR (ZMod P.q) P.n P.ℓ) : PkePublicKey P :=
  { matA := A, vecB := compressToR10 P (matVecMul (matTranspose A) s) }

/-- Encrypt message `m ∈ R_2` under `pk` with ephemeral secret `s' ∈ R_q^ℓ`. -/
def pkeEncryptFromNonce (pk : PkePublicKey P) (m : Poly2 P) (s' : VecR (ZMod P.q) P.n P.ℓ) :
    PkeCiphertext P :=
  { vecBPrime := compressToR10 P (matVecMul pk.matA s')
    cm := compressToRT P (vecDot pk.vecB (vecMap (castQP P) s') - encodeMsgPoly P m) }

/-- Decrypt ciphertext `ct` using secret vector `s ∈ R_q^ℓ`. -/
def pkeDecrypt (s : VecR (ZMod P.q) P.n P.ℓ) (ct : PkeCiphertext P) : Poly2 P :=
  decodeMsgPoly P (vecDot ct.vecBPrime (vecMap (castQP P) s) - shiftLeftFromTPoly P ct.cm)

/-- Abstract sampling interface `(GenMat, GenSecret)` mapping seeds to matrices and secrets. -/
structure KopisSamplers (Seed : Type*) where
  /-- Matrix expansion `GenMat : Seed → R_q^{ℓ×ℓ}`. -/ genMat : Seed → MatR (ZMod P.q) P.n P.ℓ
  /-- Secret vector expansion `GenSecret : Seed → R_q^ℓ`. -/ genSecret : Seed → VecR (ZMod P.q) P.n P.ℓ

/-- Seed-parameterized public-key derivation (`XiphosDerivePublicKey`). -/
def pkeDerivePublicKey {Seed : Type*} (S : KopisSamplers P Seed)
    (s : VecR (ZMod P.q) P.n P.ℓ) (matSeed : Seed) : PkePublicKey P :=
  pkeKeyGenFromSamples P (S.genMat matSeed) s

/-- Seed-parameterized Kopis PKE encryption `PkeEncrypt(encSeed, pk, m)`. -/
def pkeEncrypt {Seed : Type*} (S : KopisSamplers P Seed)
    (pk : PkePublicKey P) (m : Poly2 P) (encSeed : Seed) : PkeCiphertext P :=
  pkeEncryptFromNonce P pk m (S.genSecret encSeed)

/-! ## Deterministic PKE noise decomposition -/

/-- Exact integer LWR rounding-difference polynomial `e_{b'} ⋅ s - e_b ⋅ s'`. -/
def pkeInnerNoiseQ (A : MatR (ZMod P.q) P.n P.ℓ) (s s' : VecR (ZMod P.q) P.n P.ℓ) : PolyZ P.n :=
  vecDot (compressToR10ErrVec P (matVecMul A s')) (vecMap centeredVal s) -
    vecDot (compressToR10ErrVec P (matVecMul (matTranspose A) s)) (vecMap centeredVal s')

/-- Exact integer ciphertext-compression error polynomial `e_cm` from `CompressToRt`. -/
def pkeCiphertextNoiseP (A : MatR (ZMod P.q) P.n P.ℓ) (s s' : VecR (ZMod P.q) P.n P.ℓ)
    (m : Poly2 P) : PolyZ P.n :=
  compressToRTErrPoly P
    (vecDot (compressToR10 P (matVecMul (matTranspose A) s)) (vecMap (castQP P) s') - encodeMsgPoly P m)

/-- Total PKE noise in `R_q` scale: `pkeInnerNoiseQ + 2 ^ shiftQP * pkeCiphertextNoiseP`. -/
def pkeNoiseQ (A : MatR (ZMod P.q) P.n P.ℓ) (s s' : VecR (ZMod P.q) P.n P.ℓ)
    (m : Poly2 P) : PolyZ P.n :=
  ⟨fun k => (pkeInnerNoiseQ P A s s').coeff k +
    ((2 ^ P.shiftQP : ℕ) : ℤ) * (pkeCiphertextNoiseP P A s s' m).coeff k⟩

/-- Total PKE noise in `R_p` scale: `pkeInnerNoiseQ / 2 ^ shiftQP + pkeCiphertextNoiseP`. -/
def pkeNoiseP (A : MatR (ZMod P.q) P.n P.ℓ) (s s' : VecR (ZMod P.q) P.n P.ℓ)
    (m : Poly2 P) : PolyZ P.n :=
  ⟨fun k => (pkeInnerNoiseQ P A s s').coeff k / ((2 ^ P.shiftQP : ℕ) : ℤ) +
    (pkeCiphertextNoiseP P A s s' m).coeff k⟩

/-- **Exact `R_q` inner-product cancellation:** `scaleUpPoly (v - v') = pkeInnerNoiseQ` mod `q`. -/
theorem scaleUpPoly_v_sub_vPrime (A : MatR (ZMod P.q) P.n P.ℓ) (s s' : VecR (ZMod P.q) P.n P.ℓ) :
    let b := compressToR10 P (matVecMul (matTranspose A) s)
    let b' := compressToR10 P (matVecMul A s')
    scaleUpPoly P (vecDot b' (vecMap (castQP P) s) - vecDot b (vecMap (castQP P) s')) =
      (pkeInnerNoiseQ P A s s').map (Int.cast : ℤ → ZMod P.q) := by
  intro b b'
  have hcz : ∀ u : VecR (ZMod P.q) P.n P.ℓ, vecMap (Int.cast : ℤ → ZMod P.q) (vecMap centeredVal u) = u :=
    fun _ => funext fun _ => by ext _; exact intCast_centeredVal _
  have hdot : ∀ (e : VecR ℤ P.n P.ℓ) (u : VecR (ZMod P.q) P.n P.ℓ),
      (vecDot e (vecMap centeredVal u)).map (Int.cast : ℤ → ZMod P.q) =
        vecDot (vecMap (Int.cast : ℤ → ZMod P.q) e) u := fun e u => by
    simpa [hcz] using vecDot_map (Int.castRingHom (ZMod P.q)) e (vecMap centeredVal u)
  rw [scaleUpPoly_sub, scaleUpPoly_vecDot_castQP, scaleUpPoly_vecDot_castQP,
    scaleUpVec_compressToR10, scaleUpVec_compressToR10, vecDot_add_left, vecDot_add_left,
    vecDot_matVecMul_comm A s s', add_sub_add_left_eq_sub]
  unfold pkeInnerNoiseQ
  rw [show ∀ f g : PolyZ P.n, (f - g).map (Int.cast : ℤ → ZMod P.q) =
    f.map Int.cast - g.map Int.cast from fun _ _ => by ext _; simp, hdot, hdot]

/-- Every coefficient of `pkeInnerNoiseQ` is divisible by `2 ^ (logQ - logP)` in `ℤ`. -/
theorem shiftQP_dvd_pkeInnerNoiseQ (A : MatR (ZMod P.q) P.n P.ℓ) (s s' : VecR (ZMod P.q) P.n P.ℓ)
    (k : Fin P.n) : ((2 ^ P.shiftQP : ℕ) : ℤ) ∣ (pkeInnerNoiseQ P A s s').coeff k := by
  let diff := vecDot (compressToR10 P (matVecMul A s')) (vecMap (castQP P) s) -
    vecDot (compressToR10 P (matVecMul (matTranspose A) s)) (vecMap (castQP P) s')
  have hq : ((2 ^ P.shiftQP * (diff.coeff k).val : ℕ) : ZMod P.q) = ((pkeInnerNoiseQ P A s s').coeff k : ZMod P.q) :=
    congrArg (fun f : PolyQ P => f.coeff k) (scaleUpPoly_v_sub_vPrime P A s s')
  have hdvdQ : (P.q : ℤ) ∣ (pkeInnerNoiseQ P A s s').coeff k - ((2 ^ P.shiftQP * (diff.coeff k).val : ℕ) : ℤ) :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ P.q).mp (by rw [Int.cast_sub, Int.cast_natCast, hq, sub_self])
  have hdvdShiftQ : ((2 ^ P.shiftQP : ℕ) : ℤ) ∣ (P.q : ℤ) := ⟨P.p, by exact_mod_cast P.q_eq_shift_mul_p⟩
  simpa only [sub_add_cancel] using dvd_add (dvd_trans hdvdShiftQ hdvdQ)
    (⟨(diff.coeff k).val, by exact_mod_cast rfl⟩ :
      ((2 ^ P.shiftQP : ℕ) : ℤ) ∣ ((2 ^ P.shiftQP * (diff.coeff k).val : ℕ) : ℤ))

/-- **Exact scaling identity:** `pkeNoiseQ = 2 ^ (logQ - logP) * pkeNoiseP` coefficient-wise. -/
theorem pkeNoiseQ_eq_shift_mul_pkeNoiseP (A : MatR (ZMod P.q) P.n P.ℓ)
    (s s' : VecR (ZMod P.q) P.n P.ℓ) (m : Poly2 P) (k : Fin P.n) :
    (pkeNoiseQ P A s s' m).coeff k = ((2 ^ P.shiftQP : ℕ) : ℤ) * (pkeNoiseP P A s s' m).coeff k := by
  simp only [pkeNoiseQ, pkeNoiseP, mul_add, Int.mul_ediv_cancel' (shiftQP_dvd_pkeInnerNoiseQ P A s s' k)]

/-- Reducing `pkeInnerNoiseQ / 2 ^ shiftQP` modulo `p` recovers `v - v'` in `R_p`. -/
theorem v_sub_vPrime_coeff_eq (A : MatR (ZMod P.q) P.n P.ℓ) (s s' : VecR (ZMod P.q) P.n P.ℓ)
    (k : Fin P.n) :
    let b := compressToR10 P (matVecMul (matTranspose A) s)
    let b' := compressToR10 P (matVecMul A s')
    (vecDot b' (vecMap (castQP P) s) - vecDot b (vecMap (castQP P) s')).coeff k =
      (((pkeInnerNoiseQ P A s s').coeff k / ((2 ^ P.shiftQP : ℕ) : ℤ) : ℤ) : ZMod P.p) := by
  intro b b'; apply scaleUpCoeff_injective P
  rw [scaleUpCoeff_intCast, ← Int.cast_natCast (R := ZMod P.q), ← Int.cast_mul,
    Int.mul_ediv_cancel' (shiftQP_dvd_pkeInnerNoiseQ P A s s' k)]
  exact congrArg (fun f : PolyQ P => f.coeff k) (scaleUpPoly_v_sub_vPrime P A s s')

/-- **Exact decryption pre-shift identity:**
`(v - cm10) + h₂ = (m << (logP - 1)) + p/4 + pkeNoiseP` in `ZMod P.p`. -/
theorem decrypt_add_h2_eq (A : MatR (ZMod P.q) P.n P.ℓ) (s s' : VecR (ZMod P.q) P.n P.ℓ)
    (m : Poly2 P) (k : Fin P.n) :
    let pk := pkeKeyGenFromSamples P A s
    let ct := pkeEncryptFromNonce P pk m s'
    (vecDot ct.vecBPrime (vecMap (castQP P) s) - shiftLeftFromTPoly P ct.cm).coeff k + (P.h2 : ZMod P.p) =
      encodeMsgCoeff P (m.coeff k) + ((2 ^ (P.logP - 2) : ℕ) : ZMod P.p) +
        ((pkeNoiseP P A s s' m).coeff k : ZMod P.p) := by
  intro pk ct
  have hcm : (shiftLeftFromTPoly P ct.cm).coeff k =
      (vecDot (compressToR10 P (matVecMul (matTranspose A) s)) (vecMap (castQP P) s')).coeff k -
        encodeMsgCoeff P (m.coeff k) + (P.h1 : ZMod P.p) -
        ((2 ^ (P.shiftPT - 1) : ℕ) : ZMod P.p) -
        ((pkeCiphertextNoiseP P A s s' m).coeff k : ZMod P.p) := by
    rw [Nat.cast_pow, Nat.cast_ofNat]; exact shiftLeftFromT_compressToRTCoeff P _
  simp only [Poly.sub_coeff, hcm, h2_cast_eq P, pkeNoiseP, Int.cast_add,
    ← v_sub_vPrime_coeff_eq P A s s' k]
  set a := (vecDot ct.vecBPrime (vecMap (castQP P) s)).coeff k
  set c := (vecDot (compressToR10 P (matVecMul (matTranspose A) s)) (vecMap (castQP P) s')).coeff k
  set mc := encodeMsgCoeff P (m.coeff k)
  set H1 := (P.h1 : ZMod P.p)
  set S := ((2 ^ (P.shiftPT - 1) : ℕ) : ZMod P.p)
  set E := ((pkeCiphertextNoiseP P A s s' m).coeff k : ZMod P.p)
  set Q := ((2 ^ (P.logP - 2) : ℕ) : ZMod P.p)
  calc a - (c - mc + H1 - S - E) + (Q - S + H1)
      = (a + -c + mc + -H1 + S + E) + (Q + -S + H1) := by
          simp only [sub_eq_add_neg, neg_add, neg_neg, add_assoc]
    _ = (mc + Q + (a + -c + E)) + ((S + -S) + (-H1 + H1)) := by ac_rfl
    _ = mc + Q + (a - c + E) := by simp only [add_neg_cancel, neg_add_cancel, add_zero, sub_eq_add_neg]

/-! ## Kopis PKE correctness theorems -/

private theorem p_div_four_eq : P.p / 4 = 2 ^ (P.logP - 2) := by
  rw [P.p_eq_four_mul_quarter, Nat.mul_div_right _ (by omega)]

/-- **Kopis PKE correctness (sharp `R_p` noise threshold `[-p/4, p/4)`).** -/
theorem pkeDecrypt_pkeEncrypt_eq_of_noiseP_bounds (A : MatR (ZMod P.q) P.n P.ℓ)
    (s s' : VecR (ZMod P.q) P.n P.ℓ) (m : Poly2 P)
    (hbounds : ∀ k : Fin P.n,
      -((P.p / 4 : ℕ) : ℤ) ≤ (pkeNoiseP P A s s' m).coeff k ∧
        (pkeNoiseP P A s s' m).coeff k < ((P.p / 4 : ℕ) : ℤ)) :
    pkeDecrypt P s (pkeEncryptFromNonce P (pkeKeyGenFromSamples P A s) m s') = m := by
  ext k; have ⟨hlo, hhi⟩ := hbounds k; rw [p_div_four_eq] at hlo hhi
  exact decodeMsgCoeff_eq_of_bounds P _ (m.coeff k) ((pkeNoiseP P A s s' m).coeff k)
    (decrypt_add_h2_eq P A s s' m k) hlo hhi

/-- **Kopis PKE correctness (symmetric `R_p` noise threshold `|pkeNoiseP| < p/4`).** -/
theorem pkeDecrypt_pkeEncrypt_eq_of_abs_noiseP_lt (A : MatR (ZMod P.q) P.n P.ℓ)
    (s s' : VecR (ZMod P.q) P.n P.ℓ) (m : Poly2 P)
    (hbound : ∀ k : Fin P.n, |(pkeNoiseP P A s s' m).coeff k| < ((P.p / 4 : ℕ) : ℤ)) :
    pkeDecrypt P s (pkeEncryptFromNonce P (pkeKeyGenFromSamples P A s) m s') = m :=
  pkeDecrypt_pkeEncrypt_eq_of_noiseP_bounds P A s s' m fun k =>
    let ⟨hlo, hhi⟩ := abs_lt.mp (hbound k); ⟨hlo.le, hhi⟩

/-- **Kopis PKE correctness (sharp `R_q` noise threshold `[-q/4, q/4)`).** -/
theorem pkeDecrypt_pkeEncrypt_eq_of_noiseQ_bounds (A : MatR (ZMod P.q) P.n P.ℓ)
    (s s' : VecR (ZMod P.q) P.n P.ℓ) (m : Poly2 P)
    (hbounds : ∀ k : Fin P.n,
      -((P.q / 4 : ℕ) : ℤ) ≤ (pkeNoiseQ P A s s' m).coeff k ∧
        (pkeNoiseQ P A s s' m).coeff k < ((P.q / 4 : ℕ) : ℤ)) :
    pkeDecrypt P s (pkeEncryptFromNonce P (pkeKeyGenFromSamples P A s) m s') = m := by
  apply pkeDecrypt_pkeEncrypt_eq_of_noiseP_bounds P A s s' m
  have hq4 : P.q / 4 = 2 ^ P.shiftQP * (P.p / 4) := by
    rw [P.q_eq_shift_mul_p, p_div_four_eq, P.p_eq_four_mul_quarter,
      ← Nat.mul_assoc, Nat.mul_comm (2 ^ P.shiftQP) 4, Nat.mul_assoc, Nat.mul_div_right _ (by omega)]
  have hpos : (0 : ℤ) < ((2 ^ P.shiftQP : ℕ) : ℤ) := by exact_mod_cast Nat.two_pow_pos P.shiftQP
  intro k; have ⟨hlo, hhi⟩ := hbounds k
  rw [pkeNoiseQ_eq_shift_mul_pkeNoiseP, hq4, Nat.cast_mul] at hlo hhi
  exact ⟨le_of_mul_le_mul_left (by simpa only [mul_neg] using hlo) hpos,
    lt_of_mul_lt_mul_left hhi hpos.le⟩

/-- **Kopis PKE correctness (symmetric `R_q` noise threshold `|pkeNoiseQ| < q/4`).** -/
theorem pkeDecrypt_pkeEncrypt_eq_of_abs_noiseQ_lt (A : MatR (ZMod P.q) P.n P.ℓ)
    (s s' : VecR (ZMod P.q) P.n P.ℓ) (m : Poly2 P)
    (hbound : ∀ k : Fin P.n, |(pkeNoiseQ P A s s' m).coeff k| < ((P.q / 4 : ℕ) : ℤ)) :
    pkeDecrypt P s (pkeEncryptFromNonce P (pkeKeyGenFromSamples P A s) m s') = m :=
  pkeDecrypt_pkeEncrypt_eq_of_noiseQ_bounds P A s s' m fun k =>
    let ⟨hlo, hhi⟩ := abs_lt.mp (hbound k); ⟨hlo.le, hhi⟩

/-- **Seed-parameterized Kopis PKE correctness** via `KopisSamplers`. -/
theorem pkeDecrypt_pkeEncrypt_seed_eq {Seed : Type*} (S : KopisSamplers P Seed)
    (s : VecR (ZMod P.q) P.n P.ℓ) (matSeed encSeed : Seed) (m : Poly2 P)
    (hbound : ∀ k : Fin P.n,
      |(pkeNoiseQ P (S.genMat matSeed) s (S.genSecret encSeed) m).coeff k| < ((P.q / 4 : ℕ) : ℤ)) :
    pkeDecrypt P s (pkeEncrypt P S (pkeDerivePublicKey P S s matSeed) m encSeed) = m :=
  pkeDecrypt_pkeEncrypt_eq_of_abs_noiseQ_lt P (S.genMat matSeed) s (S.genSecret encSeed) m hbound

/-! ## Non-vacuity witness for the noise precondition -/

/-- When both secret vectors are zero, `pkeInnerNoiseQ` vanishes identically. -/
theorem pkeInnerNoiseQ_zero (A : MatR (ZMod P.q) P.n P.ℓ) :
    pkeInnerNoiseQ P A (fun _ => 0) (fun _ => 0) = 0 := by
  have hcz : vecMap centeredVal (fun _ : Fin P.ℓ => (0 : PolyQ P)) = fun _ => 0 :=
    funext fun _ => by ext _; simp [vecMap, centeredVal]
  simp [pkeInnerNoiseQ, hcz, vecDot]

/-- **Satisfiability witness for Kopis PKE correctness** with zero secrets. -/
theorem pkeDecrypt_pkeEncrypt_zero_secrets (A : MatR (ZMod P.q) P.n P.ℓ) (m : Poly2 P) :
    pkeDecrypt P (fun _ => 0)
      (pkeEncryptFromNonce P (pkeKeyGenFromSamples P A (fun _ => 0)) m (fun _ => 0)) = m := by
  apply pkeDecrypt_pkeEncrypt_eq_of_noiseP_bounds
  have hle : (2 ^ (P.shiftPT - 1) : ℤ) ≤ ((2 ^ (P.logP - 2) : ℕ) : ℤ) := by
    exact_mod_cast P.half_shiftPT_le_quarter_p
  intro k; rw [p_div_four_eq]
  simp only [pkeNoiseP, pkeInnerNoiseQ_zero, Poly.zero_coeff, Int.zero_ediv, zero_add,
    pkeCiphertextNoiseP, compressToRTErrPoly, Poly.map_coeff]
  have ⟨hlo, hhi⟩ := compressToRTErr_bounds P
    ((vecDot (compressToR10 P (matVecMul (matTranspose A) (fun _ => 0)))
      (vecMap (castQP P) (fun _ => 0)) - encodeMsgPoly P m).coeff k)
  exact ⟨by omega, by omega⟩

end PkeDefs

end Xiphos.Kopis
