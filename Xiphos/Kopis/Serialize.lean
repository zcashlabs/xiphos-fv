module

public import Xiphos.Kopis.PKE
public import Xiphos.Kopis.Ring
public import Xiphos.Params

@[expose] public section

/-!
# Kopis exact bit-packing serialization and public-key bijectivity

This module formalizes the exact little-endian bit-packing serialization and deserialization
routines of Kopis (`ref/xiphos-zcash-prototype/vendor/kopis/src/ser.rs` and
`arithmetic/plain_arith.rs`) for all four Kopis coefficient bit-widths (`10`, `4`, `6`, `1`),
length-`ℓ` vectors in `R_10^ℓ`, and full Kopis-768 / Kopis-1024 public keys and ciphertexts.

## What is here

* `ByteArr len`: fixed-length byte array `Vector UInt8 len`, definitionally identical to
  `Xiphos.Spec.Bytes len`, with computable concatenation `concatBytes` and splitting `splitBytes`
  forming a bijection.
* **Coefficient-level bit-packing** (all matching `ser.rs` bit-for-bit):
  * `serializeElem10` / `deserializeElem10`: `256 × 10`-bit polynomial ↔ `320` bytes
    (`64` groups of `4` coefficients ↔ `5` bytes).
  * `serializeElem4` / `deserializeElem4`: `256 × 4`-bit Kopis-768 `cm` ↔ `128` bytes
    (`128` groups of `2` coefficients ↔ `1` byte).
  * `serializeElem6` / `deserializeElem6`: `256 × 6`-bit Kopis-1024 `cm` ↔ `192` bytes
    (`64` groups of `4` coefficients ↔ `3` bytes).
  * `serializeElem1` / `deserializeElem1`: `256 × 1`-bit message polynomial ↔ `32` bytes
    (`32` groups of `8` bits ↔ `1` byte).
* **Vector, public-key, and ciphertext codecs**:
  * `serializeVec10` / `deserializeVec10`: `VecR (ZMod 1024) 256 ℓ ↔ ByteArr (ℓ * 320)`.
  * `serializePk768` / `deserializePk768` (`960 + 32 = 992` bytes) and
    `serializePk1024` / `deserializePk1024` (`1280 + 32 = 1312` bytes).
  * `serializeCt768` / `deserializeCt768` (`960 + 128 = 1088` bytes) and
    `serializeCt1024` / `deserializeCt1024` (`1280 + 192 = 1472` bytes).
* **Exact round-trip identities and bijectivity**: both `deserialize ∘ serialize = id` and
  `serialize ∘ deserialize = id` are proved for every codec, yielding `Function.Bijective` for all
  widths and composite wire formats.
* **Machine-checked Pass-2 Spec Finding #1 (`kopis768_every_992_byte_pk_valid`,
  `kopis1024_every_1312_byte_pk_valid`)**: `serializePk768` is a bijection onto `ByteArr 992` (and
  `serializePk1024` onto `ByteArr 1312`), proving formally that every `992`-byte string is a valid
  Kopis-768 public key and every `1312`-byte string is a valid Kopis-1024 public key.
-/

namespace Xiphos.Kopis

/-! ## Fixed-length byte arrays, concatenation, and splitting -/

/-- Fixed-length byte array of length `len`, matching `Xiphos.Spec.Bytes len` (`Vector UInt8 len`). -/
abbrev ByteArr (len : ℕ) : Type := Vector UInt8 len

/-- Extensionality helper for `ByteArr`: two byte arrays are equal iff they agree at every
index `i < len`. -/
theorem byteArr_ext {len : ℕ} {a b : ByteArr len}
    (h : ∀ (i : ℕ) (hi : i < len), a[i] = b[i]) : a = b :=
  Vector.ext h

/-- Convert a natural number `< 256` to a `UInt8` with exact `.toNat` recovery. -/
private theorem toNat_ofNat_of_lt {x : ℕ} (hx : x < 256) : (UInt8.ofNat x).toNat = x := by
  change (BitVec.ofNat 8 x).toNat = x
  rw [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt hx

/-- Every `UInt8` has `.toNat < 256`. -/
private theorem uint8_toNat_lt (b : UInt8) : b.toNat < 256 := b.toBitVec.isLt

/-- Constructing `UInt8.ofNat b.toNat` recovers `b`. -/
private theorem uint8_ofNat_toNat (b : UInt8) : UInt8.ofNat b.toNat = b :=
  UInt8.ofNat_toNat

/-- Concatenate two byte arrays `a : ByteArr m` and `b : ByteArr k` into `ByteArr (m + k)`. -/
def concatBytes {m k : ℕ} (a : ByteArr m) (b : ByteArr k) : ByteArr (m + k) :=
  Vector.ofFn fun i : Fin (m + k) =>
    if h : i.val < m then a[i.val]'h else b[i.val - m]'(by omega)

/-- Split a byte array `ab : ByteArr (m + k)` into its `m`-byte prefix and `k`-byte suffix. -/
def splitBytes {m k : ℕ} (ab : ByteArr (m + k)) : ByteArr m × ByteArr k :=
  (Vector.ofFn fun i : Fin m => ab[i.val]'(by omega),
   Vector.ofFn fun j : Fin k => ab[m + j.val]'(by omega))

/-- Splitting a concatenated byte array recovers the original pair. -/
theorem splitBytes_concatBytes {m k : ℕ} (a : ByteArr m) (b : ByteArr k) :
    splitBytes (concatBytes a b) = (a, b) := by
  ext i hi
  · simp [splitBytes, concatBytes]
  · simp [splitBytes, concatBytes]

/-- Concatenating a split byte array recovers the original byte array. -/
theorem concatBytes_splitBytes {m k : ℕ} (ab : ByteArr (m + k)) :
    let p := splitBytes ab
    concatBytes p.1 p.2 = ab := by
  apply byteArr_ext
  intro i hi
  simp only [concatBytes, splitBytes, Vector.getElem_ofFn]
  split_ifs with h
  · rfl
  · congr 1
    omega

/-! ## 10-bit coefficient packing (`R10`: `256 × 10` bits = `320` bytes) -/

/-- Pack one 4-coefficient group `(d0, d1, d2, d3)` of 10-bit integers into 5 bytes, matching
`serialize_10` in `vendor/kopis/src/ser.rs`. -/
def pack10Group (d0 d1 d2 d3 : ZMod 1024) (r : Fin 5) : UInt8 :=
  let v0 := d0.val
  let v1 := d1.val
  let v2 := d2.val
  let v3 := d3.val
  match r.val with
  | 0 => UInt8.ofNat (v0 % 256)
  | 1 => UInt8.ofNat (v0 / 256 + (v1 % 64) * 4)
  | 2 => UInt8.ofNat (v1 / 64 + (v2 % 16) * 16)
  | 3 => UInt8.ofNat (v2 / 16 + (v3 % 4) * 64)
  | _ => UInt8.ofNat (v3 / 4)

/-- Unpack one 5-byte group `(b0, b1, b2, b3, b4)` into 4 coefficients in `ZMod 1024`, matching
`deserialize_10` in `vendor/kopis/src/ser.rs`. -/
def unpack10Group (b0 b1 b2 b3 b4 : UInt8) (q : Fin 4) : ZMod 1024 :=
  let n0 := b0.toNat
  let n1 := b1.toNat
  let n2 := b2.toNat
  let n3 := b3.toNat
  let n4 := b4.toNat
  match q.val with
  | 0 => ((n0 + (n1 % 4) * 256 : ℕ) : ZMod 1024)
  | 1 => ((n1 / 4 + (n2 % 16) * 64 : ℕ) : ZMod 1024)
  | 2 => ((n2 / 16 + (n3 % 64) * 16 : ℕ) : ZMod 1024)
  | _ => ((n3 / 64 + n4 * 4 : ℕ) : ZMod 1024)

/-- Exact 4-coefficient ↔ 5-byte round-trip (`unpack10Group ∘ pack10Group = id`). -/
theorem unpack10Group_pack10Group (d0 d1 d2 d3 : ZMod 1024) (q : Fin 4) :
    unpack10Group
      (pack10Group d0 d1 d2 d3 ⟨0, by omega⟩)
      (pack10Group d0 d1 d2 d3 ⟨1, by omega⟩)
      (pack10Group d0 d1 d2 d3 ⟨2, by omega⟩)
      (pack10Group d0 d1 d2 d3 ⟨3, by omega⟩)
      (pack10Group d0 d1 d2 d3 ⟨4, by omega⟩) q =
    match q.val with
    | 0 => d0
    | 1 => d1
    | 2 => d2
    | _ => d3 := by
  have h0 : d0.val < 1024 := d0.val_lt
  have h1 : d1.val < 1024 := d1.val_lt
  have h2 : d2.val < 1024 := d2.val_lt
  have h3 : d3.val < 1024 := d3.val_lt
  unfold unpack10Group pack10Group
  simp only [toNat_ofNat_of_lt (by omega : d0.val % 256 < 256),
    toNat_ofNat_of_lt (by omega : d0.val / 256 + (d1.val % 64) * 4 < 256),
    toNat_ofNat_of_lt (by omega : d1.val / 64 + (d2.val % 16) * 16 < 256),
    toNat_ofNat_of_lt (by omega : d2.val / 16 + (d3.val % 4) * 64 < 256),
    toNat_ofNat_of_lt (by omega : d3.val / 4 < 256)]
  rcases q with ⟨q, hq⟩
  match q with
  | 0 =>
    dsimp only
    have heq : d0.val % 256 + (d0.val / 256 + d1.val % 64 * 4) % 4 * 256 = d0.val := by omega
    rw [heq, ZMod.natCast_zmod_val]; rfl
  | 1 =>
    dsimp only
    have heq : (d0.val / 256 + d1.val % 64 * 4) / 4 +
        (d1.val / 64 + d2.val % 16 * 16) % 16 * 64 = d1.val := by omega
    rw [heq, ZMod.natCast_zmod_val]; rfl
  | 2 =>
    dsimp only
    have heq : (d1.val / 64 + d2.val % 16 * 16) / 16 +
        (d2.val / 16 + d3.val % 4 * 64) % 64 * 16 = d2.val := by omega
    rw [heq, ZMod.natCast_zmod_val]; rfl
  | 3 =>
    dsimp only
    have heq : (d2.val / 16 + d3.val % 4 * 64) / 64 + d3.val / 4 * 4 = d3.val := by omega
    rw [heq, ZMod.natCast_zmod_val]; rfl

/-- Exact 5-byte ↔ 4-coefficient round-trip (`pack10Group ∘ unpack10Group = id`). -/
theorem pack10Group_unpack10Group (b0 b1 b2 b3 b4 : UInt8) (r : Fin 5) :
    pack10Group
      (unpack10Group b0 b1 b2 b3 b4 ⟨0, by omega⟩)
      (unpack10Group b0 b1 b2 b3 b4 ⟨1, by omega⟩)
      (unpack10Group b0 b1 b2 b3 b4 ⟨2, by omega⟩)
      (unpack10Group b0 b1 b2 b3 b4 ⟨3, by omega⟩) r =
    match r.val with
    | 0 => b0
    | 1 => b1
    | 2 => b2
    | 3 => b3
    | _ => b4 := by
  have hb0 := uint8_toNat_lt b0
  have hb1 := uint8_toNat_lt b1
  have hb2 := uint8_toNat_lt b2
  have hb3 := uint8_toNat_lt b3
  have hb4 := uint8_toNat_lt b4
  unfold pack10Group unpack10Group
  simp only [ZMod.val_natCast_of_lt (by omega : b0.toNat + (b1.toNat % 4) * 256 < 1024),
    ZMod.val_natCast_of_lt (by omega : b1.toNat / 4 + (b2.toNat % 16) * 64 < 1024),
    ZMod.val_natCast_of_lt (by omega : b2.toNat / 16 + (b3.toNat % 64) * 16 < 1024),
    ZMod.val_natCast_of_lt (by omega : b3.toNat / 64 + b4.toNat * 4 < 1024)]
  rcases r with ⟨r, hr⟩
  match r with
  | 0 =>
    dsimp only
    have heq : (b0.toNat + b1.toNat % 4 * 256) % 256 = b0.toNat := by omega
    rw [heq, uint8_ofNat_toNat]; rfl
  | 1 =>
    dsimp only
    have heq : (b0.toNat + b1.toNat % 4 * 256) / 256 +
        (b1.toNat / 4 + b2.toNat % 16 * 64) % 64 * 4 = b1.toNat := by omega
    rw [heq, uint8_ofNat_toNat]; rfl
  | 2 =>
    dsimp only
    have heq : (b1.toNat / 4 + b2.toNat % 16 * 64) / 64 +
        (b2.toNat / 16 + b3.toNat % 64 * 16) % 16 * 16 = b2.toNat := by omega
    rw [heq, uint8_ofNat_toNat]; rfl
  | 3 =>
    dsimp only
    have heq : (b2.toNat / 16 + b3.toNat % 64 * 16) / 16 +
        (b3.toNat / 64 + b4.toNat * 4) % 4 * 64 = b3.toNat := by omega
    rw [heq, uint8_ofNat_toNat]; rfl
  | 4 =>
    dsimp only
    have heq : (b3.toNat / 64 + b4.toNat * 4) / 4 = b4.toNat := by omega
    rw [heq, uint8_ofNat_toNat]; rfl

/-- Serialize a 10-bit Kopis ring element (`Poly (ZMod 1024) 256`) into `320` bytes, packing `64`
groups of `4` coefficients into `5` bytes each (`serialize_10` in `vendor/kopis/src/ser.rs`). -/
def serializeElem10 (f : Poly (ZMod 1024) 256) : ByteArr 320 :=
  Vector.ofFn fun idx : Fin 320 =>
    let g := idx.val / 5
    let r : Fin 5 := ⟨idx.val % 5, Nat.mod_lt _ (by omega)⟩
    pack10Group
      (f.coeff ⟨4 * g, by omega⟩)
      (f.coeff ⟨4 * g + 1, by omega⟩)
      (f.coeff ⟨4 * g + 2, by omega⟩)
      (f.coeff ⟨4 * g + 3, by omega⟩) r

/-- Deserialize `320` bytes into a 10-bit Kopis ring element (`Poly (ZMod 1024) 256`), unpacking
`64` groups of `5` bytes into `4` coefficients each (`deserialize_10` in `vendor/kopis/src/ser.rs`). -/
def deserializeElem10 (bs : ByteArr 320) : Poly (ZMod 1024) 256 :=
  ⟨fun idx : Fin 256 =>
    let g := idx.val / 4
    let q : Fin 4 := ⟨idx.val % 4, Nat.mod_lt _ (by omega)⟩
    unpack10Group
      (bs[5 * g]'(by omega))
      (bs[5 * g + 1]'(by omega))
      (bs[5 * g + 2]'(by omega))
      (bs[5 * g + 3]'(by omega))
      (bs[5 * g + 4]'(by omega)) q⟩

/-- Exact round-trip: `deserializeElem10 (serializeElem10 f) = f`. -/
theorem deserializeElem10_serializeElem10 (f : Poly (ZMod 1024) 256) :
    deserializeElem10 (serializeElem10 f) = f := by
  ext ⟨i, hi⟩
  simp only [deserializeElem10, serializeElem10, Vector.getElem_ofFn]
  have hdiv0 : 5 * (i / 4) / 5 = i / 4 := by omega
  have hdiv1 : (5 * (i / 4) + 1) / 5 = i / 4 := by omega
  have hdiv2 : (5 * (i / 4) + 2) / 5 = i / 4 := by omega
  have hdiv3 : (5 * (i / 4) + 3) / 5 = i / 4 := by omega
  have hdiv4 : (5 * (i / 4) + 4) / 5 = i / 4 := by omega
  have hmod0 : 5 * (i / 4) % 5 = 0 := by omega
  have hmod1 : (5 * (i / 4) + 1) % 5 = 1 := by omega
  have hmod2 : (5 * (i / 4) + 2) % 5 = 2 := by omega
  have hmod3 : (5 * (i / 4) + 3) % 5 = 3 := by omega
  have hmod4 : (5 * (i / 4) + 4) % 5 = 4 := by omega
  simp only [hdiv0, hdiv1, hdiv2, hdiv3, hdiv4, hmod0, hmod1, hmod2, hmod3, hmod4]
  rw [unpack10Group_pack10Group]
  have hrem : i % 4 = 0 ∨ i % 4 = 1 ∨ i % 4 = 2 ∨ i % 4 = 3 := by omega
  rcases hrem with h | h | h | h <;> simp only [h] <;> congr 1 <;> exact Fin.ext (by dsimp only; omega)

/-- Exact round-trip: `serializeElem10 (deserializeElem10 bs) = bs`. -/
theorem serializeElem10_deserializeElem10 (bs : ByteArr 320) :
    serializeElem10 (deserializeElem10 bs) = bs := by
  apply byteArr_ext
  intro j hj
  simp only [serializeElem10, deserializeElem10, Vector.getElem_ofFn]
  have hdiv0 : 4 * (j / 5) / 4 = j / 5 := by omega
  have hdiv1 : (4 * (j / 5) + 1) / 4 = j / 5 := by omega
  have hdiv2 : (4 * (j / 5) + 2) / 4 = j / 5 := by omega
  have hdiv3 : (4 * (j / 5) + 3) / 4 = j / 5 := by omega
  have hmod0 : 4 * (j / 5) % 4 = 0 := by omega
  have hmod1 : (4 * (j / 5) + 1) % 4 = 1 := by omega
  have hmod2 : (4 * (j / 5) + 2) % 4 = 2 := by omega
  have hmod3 : (4 * (j / 5) + 3) % 4 = 3 := by omega
  simp only [hdiv0, hdiv1, hdiv2, hdiv3, hmod0, hmod1, hmod2, hmod3]
  rw [pack10Group_unpack10Group]
  have hrem : j % 5 = 0 ∨ j % 5 = 1 ∨ j % 5 = 2 ∨ j % 5 = 3 ∨ j % 5 = 4 := by omega
  rcases hrem with h | h | h | h | h <;> simp only [h] <;> congr 1 <;> omega

/-- `serializeElem10` is a bijection between `Poly (ZMod 1024) 256` and `ByteArr 320`. -/
theorem serializeElem10_bijective : Function.Bijective serializeElem10 :=
  Function.bijective_iff_has_inverse.mpr
    ⟨deserializeElem10, deserializeElem10_serializeElem10, serializeElem10_deserializeElem10⟩

/-! ## 4-bit coefficient packing (`R4`, Kopis-768 `cm`: `256 × 4` bits = `128` bytes) -/

/-- Serialize a 4-bit Kopis-768 `cm` polynomial (`Poly (ZMod 16) 256`) into `128` bytes, packing
`2` coefficients per byte (`serialize_generic::<4>` in `vendor/kopis/src/ser.rs`). -/
def serializeElem4 (f : Poly (ZMod 16) 256) : ByteArr 128 :=
  Vector.ofFn fun idx : Fin 128 =>
    UInt8.ofNat ((f.coeff ⟨2 * idx.val, by omega⟩).val +
      (f.coeff ⟨2 * idx.val + 1, by omega⟩).val * 16)

/-- Deserialize `128` bytes into a 4-bit Kopis-768 `cm` polynomial (`Poly (ZMod 16) 256`),
matching `deserialize_generic::<256, 4>` in `vendor/kopis/src/ser.rs`. -/
def deserializeElem4 (bs : ByteArr 128) : Poly (ZMod 16) 256 :=
  ⟨fun idx : Fin 256 =>
    let b := (bs[idx.val / 2]'(by omega)).toNat
    if idx.val % 2 = 0 then ((b % 16 : ℕ) : ZMod 16) else ((b / 16 : ℕ) : ZMod 16)⟩

/-- Exact round-trip: `deserializeElem4 (serializeElem4 f) = f`. -/
theorem deserializeElem4_serializeElem4 (f : Poly (ZMod 16) 256) :
    deserializeElem4 (serializeElem4 f) = f := by
  ext ⟨i, hi⟩
  simp only [deserializeElem4, serializeElem4, Vector.getElem_ofFn]
  have h0 : (f.coeff ⟨2 * (i / 2), by omega⟩).val < 16 := (f.coeff _).val_lt
  have h1 : (f.coeff ⟨2 * (i / 2) + 1, by omega⟩).val < 16 := (f.coeff _).val_lt
  rw [toNat_ofNat_of_lt (by omega)]
  split_ifs with hpar
  · have hmod : ((f.coeff ⟨2 * (i / 2), by omega⟩).val +
        (f.coeff ⟨2 * (i / 2) + 1, by omega⟩).val * 16) % 16 =
        (f.coeff ⟨2 * (i / 2), by omega⟩).val := by omega
    rw [hmod, ZMod.natCast_zmod_val]
    congr 1; exact Fin.ext (by dsimp only; omega)
  · have hdiv : ((f.coeff ⟨2 * (i / 2), by omega⟩).val +
        (f.coeff ⟨2 * (i / 2) + 1, by omega⟩).val * 16) / 16 =
        (f.coeff ⟨2 * (i / 2) + 1, by omega⟩).val := by omega
    rw [hdiv, ZMod.natCast_zmod_val]
    congr 1; exact Fin.ext (by dsimp only; omega)

/-- Exact round-trip: `serializeElem4 (deserializeElem4 bs) = bs`. -/
theorem serializeElem4_deserializeElem4 (bs : ByteArr 128) :
    serializeElem4 (deserializeElem4 bs) = bs := by
  apply byteArr_ext
  intro j hj
  simp only [serializeElem4, deserializeElem4, Vector.getElem_ofFn]
  have hdiv0 : 2 * j / 2 = j := by omega
  have hdiv1 : (2 * j + 1) / 2 = j := by omega
  have hmod0 : 2 * j % 2 = 0 := by omega
  have hmod1 : (2 * j + 1) % 2 ≠ 0 := by omega
  simp only [hdiv0, hdiv1, hmod0, hmod1, ↓reduceIte]
  have hbj := uint8_toNat_lt bs[j]
  rw [ZMod.val_natCast_of_lt (by omega : bs[j].toNat % 16 < 16),
    ZMod.val_natCast_of_lt (by omega : bs[j].toNat / 16 < 16)]
  have heq : bs[j].toNat % 16 + bs[j].toNat / 16 * 16 = bs[j].toNat := by omega
  rw [heq, uint8_ofNat_toNat]

/-- `serializeElem4` is a bijection between `Poly (ZMod 16) 256` and `ByteArr 128`. -/
theorem serializeElem4_bijective : Function.Bijective serializeElem4 :=
  Function.bijective_iff_has_inverse.mpr
    ⟨deserializeElem4, deserializeElem4_serializeElem4, serializeElem4_deserializeElem4⟩

/-! ## 6-bit coefficient packing (`R6`, Kopis-1024 `cm`: `256 × 6` bits = `192` bytes) -/

/-- Pack one 4-coefficient group `(d0, d1, d2, d3)` of 6-bit integers into 3 bytes, matching
`serialize_generic::<6>` in `vendor/kopis/src/ser.rs`. -/
def pack6Group (d0 d1 d2 d3 : ZMod 64) (r : Fin 3) : UInt8 :=
  let v0 := d0.val
  let v1 := d1.val
  let v2 := d2.val
  let v3 := d3.val
  match r.val with
  | 0 => UInt8.ofNat (v0 + (v1 % 4) * 64)
  | 1 => UInt8.ofNat (v1 / 4 + (v2 % 16) * 16)
  | _ => UInt8.ofNat (v2 / 16 + v3 * 4)

/-- Unpack one 3-byte group `(b0, b1, b2)` into 4 coefficients in `ZMod 64`, matching
`deserialize_generic::<256, 6>` in `vendor/kopis/src/ser.rs`. -/
def unpack6Group (b0 b1 b2 : UInt8) (q : Fin 4) : ZMod 64 :=
  let n0 := b0.toNat
  let n1 := b1.toNat
  let n2 := b2.toNat
  match q.val with
  | 0 => ((n0 % 64 : ℕ) : ZMod 64)
  | 1 => ((n0 / 64 + (n1 % 16) * 4 : ℕ) : ZMod 64)
  | 2 => ((n1 / 16 + (n2 % 4) * 16 : ℕ) : ZMod 64)
  | _ => ((n2 / 4 : ℕ) : ZMod 64)

/-- Exact 4-coefficient ↔ 3-byte round-trip (`unpack6Group ∘ pack6Group = id`). -/
theorem unpack6Group_pack6Group (d0 d1 d2 d3 : ZMod 64) (q : Fin 4) :
    unpack6Group
      (pack6Group d0 d1 d2 d3 ⟨0, by omega⟩)
      (pack6Group d0 d1 d2 d3 ⟨1, by omega⟩)
      (pack6Group d0 d1 d2 d3 ⟨2, by omega⟩) q =
    match q.val with
    | 0 => d0
    | 1 => d1
    | 2 => d2
    | _ => d3 := by
  have h0 : d0.val < 64 := d0.val_lt
  have h1 : d1.val < 64 := d1.val_lt
  have h2 : d2.val < 64 := d2.val_lt
  have h3 : d3.val < 64 := d3.val_lt
  unfold unpack6Group pack6Group
  simp only [toNat_ofNat_of_lt (by omega : d0.val + (d1.val % 4) * 64 < 256),
    toNat_ofNat_of_lt (by omega : d1.val / 4 + (d2.val % 16) * 16 < 256),
    toNat_ofNat_of_lt (by omega : d2.val / 16 + d3.val * 4 < 256)]
  rcases q with ⟨q, hq⟩
  match q with
  | 0 =>
    dsimp only
    have heq : (d0.val + d1.val % 4 * 64) % 64 = d0.val := by omega
    rw [heq, ZMod.natCast_zmod_val]; rfl
  | 1 =>
    dsimp only
    have heq : (d0.val + d1.val % 4 * 64) / 64 +
        (d1.val / 4 + d2.val % 16 * 16) % 16 * 4 = d1.val := by omega
    rw [heq, ZMod.natCast_zmod_val]; rfl
  | 2 =>
    dsimp only
    have heq : (d1.val / 4 + d2.val % 16 * 16) / 16 +
        (d2.val / 16 + d3.val * 4) % 4 * 16 = d2.val := by omega
    rw [heq, ZMod.natCast_zmod_val]; rfl
  | 3 =>
    dsimp only
    have heq : (d2.val / 16 + d3.val * 4) / 4 = d3.val := by omega
    rw [heq, ZMod.natCast_zmod_val]; rfl

/-- Exact 3-byte ↔ 4-coefficient round-trip (`pack6Group ∘ unpack6Group = id`). -/
theorem pack6Group_unpack6Group (b0 b1 b2 : UInt8) (r : Fin 3) :
    pack6Group
      (unpack6Group b0 b1 b2 ⟨0, by omega⟩)
      (unpack6Group b0 b1 b2 ⟨1, by omega⟩)
      (unpack6Group b0 b1 b2 ⟨2, by omega⟩)
      (unpack6Group b0 b1 b2 ⟨3, by omega⟩) r =
    match r.val with
    | 0 => b0
    | 1 => b1
    | _ => b2 := by
  have hb0 := uint8_toNat_lt b0
  have hb1 := uint8_toNat_lt b1
  have hb2 := uint8_toNat_lt b2
  unfold pack6Group unpack6Group
  simp only [ZMod.val_natCast_of_lt (by omega : b0.toNat % 64 < 64),
    ZMod.val_natCast_of_lt (by omega : b0.toNat / 64 + (b1.toNat % 16) * 4 < 64),
    ZMod.val_natCast_of_lt (by omega : b1.toNat / 16 + (b2.toNat % 4) * 16 < 64),
    ZMod.val_natCast_of_lt (by omega : b2.toNat / 4 < 64)]
  rcases r with ⟨r, hr⟩
  match r with
  | 0 =>
    dsimp only
    have heq : b0.toNat % 64 + (b0.toNat / 64 + b1.toNat % 16 * 4) % 4 * 64 = b0.toNat := by omega
    rw [heq, uint8_ofNat_toNat]; rfl
  | 1 =>
    dsimp only
    have heq : (b0.toNat / 64 + b1.toNat % 16 * 4) / 4 +
        (b1.toNat / 16 + b2.toNat % 4 * 16) % 16 * 16 = b1.toNat := by omega
    rw [heq, uint8_ofNat_toNat]; rfl
  | 2 =>
    dsimp only
    have heq : (b1.toNat / 16 + b2.toNat % 4 * 16) / 16 + b2.toNat / 4 * 4 = b2.toNat := by omega
    rw [heq, uint8_ofNat_toNat]; rfl

/-- Serialize a 6-bit Kopis-1024 `cm` polynomial (`Poly (ZMod 64) 256`) into `192` bytes, packing
`64` groups of `4` coefficients into `3` bytes each (`serialize_generic::<6>` in
`vendor/kopis/src/ser.rs`). -/
def serializeElem6 (f : Poly (ZMod 64) 256) : ByteArr 192 :=
  Vector.ofFn fun idx : Fin 192 =>
    let g := idx.val / 3
    let r : Fin 3 := ⟨idx.val % 3, Nat.mod_lt _ (by omega)⟩
    pack6Group
      (f.coeff ⟨4 * g, by omega⟩)
      (f.coeff ⟨4 * g + 1, by omega⟩)
      (f.coeff ⟨4 * g + 2, by omega⟩)
      (f.coeff ⟨4 * g + 3, by omega⟩) r

/-- Deserialize `192` bytes into a 6-bit Kopis-1024 `cm` polynomial (`Poly (ZMod 64) 256`),
unpacking `64` groups of `3` bytes into `4` coefficients each (`deserialize_generic::<256, 6>` in
`vendor/kopis/src/ser.rs`). -/
def deserializeElem6 (bs : ByteArr 192) : Poly (ZMod 64) 256 :=
  ⟨fun idx : Fin 256 =>
    let g := idx.val / 4
    let q : Fin 4 := ⟨idx.val % 4, Nat.mod_lt _ (by omega)⟩
    unpack6Group
      (bs[3 * g]'(by omega))
      (bs[3 * g + 1]'(by omega))
      (bs[3 * g + 2]'(by omega)) q⟩

/-- Exact round-trip: `deserializeElem6 (serializeElem6 f) = f`. -/
theorem deserializeElem6_serializeElem6 (f : Poly (ZMod 64) 256) :
    deserializeElem6 (serializeElem6 f) = f := by
  ext ⟨i, hi⟩
  simp only [deserializeElem6, serializeElem6, Vector.getElem_ofFn]
  have hdiv0 : 3 * (i / 4) / 3 = i / 4 := by omega
  have hdiv1 : (3 * (i / 4) + 1) / 3 = i / 4 := by omega
  have hdiv2 : (3 * (i / 4) + 2) / 3 = i / 4 := by omega
  have hmod0 : 3 * (i / 4) % 3 = 0 := by omega
  have hmod1 : (3 * (i / 4) + 1) % 3 = 1 := by omega
  have hmod2 : (3 * (i / 4) + 2) % 3 = 2 := by omega
  simp only [hdiv0, hdiv1, hdiv2, hmod0, hmod1, hmod2]
  rw [unpack6Group_pack6Group]
  have hrem : i % 4 = 0 ∨ i % 4 = 1 ∨ i % 4 = 2 ∨ i % 4 = 3 := by omega
  rcases hrem with h | h | h | h <;> simp only [h] <;> congr 1 <;> exact Fin.ext (by dsimp only; omega)

/-- Exact round-trip: `serializeElem6 (deserializeElem6 bs) = bs`. -/
theorem serializeElem6_deserializeElem6 (bs : ByteArr 192) :
    serializeElem6 (deserializeElem6 bs) = bs := by
  apply byteArr_ext
  intro j hj
  simp only [serializeElem6, deserializeElem6, Vector.getElem_ofFn]
  have hdiv0 : 4 * (j / 3) / 4 = j / 3 := by omega
  have hdiv1 : (4 * (j / 3) + 1) / 4 = j / 3 := by omega
  have hdiv2 : (4 * (j / 3) + 2) / 4 = j / 3 := by omega
  have hdiv3 : (4 * (j / 3) + 3) / 4 = j / 3 := by omega
  have hmod0 : 4 * (j / 3) % 4 = 0 := by omega
  have hmod1 : (4 * (j / 3) + 1) % 4 = 1 := by omega
  have hmod2 : (4 * (j / 3) + 2) % 4 = 2 := by omega
  have hmod3 : (4 * (j / 3) + 3) % 4 = 3 := by omega
  simp only [hdiv0, hdiv1, hdiv2, hdiv3, hmod0, hmod1, hmod2, hmod3]
  rw [pack6Group_unpack6Group]
  have hrem : j % 3 = 0 ∨ j % 3 = 1 ∨ j % 3 = 2 := by omega
  rcases hrem with h | h | h <;> simp only [h] <;> congr 1 <;> omega

/-- `serializeElem6` is a bijection between `Poly (ZMod 64) 256` and `ByteArr 192`. -/
theorem serializeElem6_bijective : Function.Bijective serializeElem6 :=
  Function.bijective_iff_has_inverse.mpr
    ⟨deserializeElem6, deserializeElem6_serializeElem6, serializeElem6_deserializeElem6⟩

/-! ## 1-bit message packing (`R1`: `256 × 1` bit = `32` bytes) -/

/-- Pack `8` message bits `(b0, ..., b7)` into one little-endian byte, matching
`serialize_generic::<1>` in `vendor/kopis/src/ser.rs`. -/
def pack1Byte (d0 d1 d2 d3 d4 d5 d6 d7 : ZMod 2) : UInt8 :=
  UInt8.ofNat (d0.val + d1.val * 2 + d2.val * 4 + d3.val * 8 +
    d4.val * 16 + d5.val * 32 + d6.val * 64 + d7.val * 128)

/-- Extract bit `k : Fin 8` from byte `b` as an element of `ZMod 2`, matching
`deserialize_generic::<256, 1>` in `vendor/kopis/src/ser.rs`. -/
def unpack1Bit (b : UInt8) (k : Fin 8) : ZMod 2 :=
  (((b.toNat / 2 ^ k.val) % 2 : ℕ) : ZMod 2)

/-- Exact 8-bit ↔ 1-byte round-trip (`unpack1Bit ∘ pack1Byte = id`). -/
theorem unpack1Bit_pack1Byte (d0 d1 d2 d3 d4 d5 d6 d7 : ZMod 2) (k : Fin 8) :
    unpack1Bit (pack1Byte d0 d1 d2 d3 d4 d5 d6 d7) k =
    match k.val with
    | 0 => d0
    | 1 => d1
    | 2 => d2
    | 3 => d3
    | 4 => d4
    | 5 => d5
    | 6 => d6
    | _ => d7 := by
  have h0 := d0.val_lt; have h1 := d1.val_lt; have h2 := d2.val_lt; have h3 := d3.val_lt
  have h4 := d4.val_lt; have h5 := d5.val_lt; have h6 := d6.val_lt; have h7 := d7.val_lt
  unfold unpack1Bit pack1Byte
  rw [toNat_ofNat_of_lt (by omega)]
  rcases k with ⟨k, hk⟩
  match k with
  | 0 =>
    dsimp only
    have heq : (d0.val + d1.val * 2 + d2.val * 4 + d3.val * 8 + d4.val * 16 +
        d5.val * 32 + d6.val * 64 + d7.val * 128) / 2 ^ 0 % 2 = d0.val := by omega
    rw [heq, ZMod.natCast_zmod_val]; rfl
  | 1 =>
    dsimp only
    have heq : (d0.val + d1.val * 2 + d2.val * 4 + d3.val * 8 + d4.val * 16 +
        d5.val * 32 + d6.val * 64 + d7.val * 128) / 2 ^ 1 % 2 = d1.val := by omega
    rw [heq, ZMod.natCast_zmod_val]; rfl
  | 2 =>
    dsimp only
    have heq : (d0.val + d1.val * 2 + d2.val * 4 + d3.val * 8 + d4.val * 16 +
        d5.val * 32 + d6.val * 64 + d7.val * 128) / 2 ^ 2 % 2 = d2.val := by omega
    rw [heq, ZMod.natCast_zmod_val]; rfl
  | 3 =>
    dsimp only
    have heq : (d0.val + d1.val * 2 + d2.val * 4 + d3.val * 8 + d4.val * 16 +
        d5.val * 32 + d6.val * 64 + d7.val * 128) / 2 ^ 3 % 2 = d3.val := by omega
    rw [heq, ZMod.natCast_zmod_val]; rfl
  | 4 =>
    dsimp only
    have heq : (d0.val + d1.val * 2 + d2.val * 4 + d3.val * 8 + d4.val * 16 +
        d5.val * 32 + d6.val * 64 + d7.val * 128) / 2 ^ 4 % 2 = d4.val := by omega
    rw [heq, ZMod.natCast_zmod_val]; rfl
  | 5 =>
    dsimp only
    have heq : (d0.val + d1.val * 2 + d2.val * 4 + d3.val * 8 + d4.val * 16 +
        d5.val * 32 + d6.val * 64 + d7.val * 128) / 2 ^ 5 % 2 = d5.val := by omega
    rw [heq, ZMod.natCast_zmod_val]; rfl
  | 6 =>
    dsimp only
    have heq : (d0.val + d1.val * 2 + d2.val * 4 + d3.val * 8 + d4.val * 16 +
        d5.val * 32 + d6.val * 64 + d7.val * 128) / 2 ^ 6 % 2 = d6.val := by omega
    rw [heq, ZMod.natCast_zmod_val]; rfl
  | 7 =>
    dsimp only
    have heq : (d0.val + d1.val * 2 + d2.val * 4 + d3.val * 8 + d4.val * 16 +
        d5.val * 32 + d6.val * 64 + d7.val * 128) / 2 ^ 7 % 2 = d7.val := by omega
    rw [heq, ZMod.natCast_zmod_val]; rfl

/-- Exact 1-byte ↔ 8-bit round-trip (`pack1Byte ∘ unpack1Bit = id`). -/
theorem pack1Byte_unpack1Bit (b : UInt8) :
    pack1Byte
      (unpack1Bit b ⟨0, by omega⟩) (unpack1Bit b ⟨1, by omega⟩)
      (unpack1Bit b ⟨2, by omega⟩) (unpack1Bit b ⟨3, by omega⟩)
      (unpack1Bit b ⟨4, by omega⟩) (unpack1Bit b ⟨5, by omega⟩)
      (unpack1Bit b ⟨6, by omega⟩) (unpack1Bit b ⟨7, by omega⟩) = b := by
  have hb := uint8_toNat_lt b
  unfold pack1Byte unpack1Bit
  simp only [ZMod.val_natCast_of_lt (Nat.mod_lt _ (by omega : 0 < 2))]
  have heq : b.toNat / 2 ^ 0 % 2 + b.toNat / 2 ^ 1 % 2 * 2 + b.toNat / 2 ^ 2 % 2 * 4 +
      b.toNat / 2 ^ 3 % 2 * 8 + b.toNat / 2 ^ 4 % 2 * 16 + b.toNat / 2 ^ 5 % 2 * 32 +
      b.toNat / 2 ^ 6 % 2 * 64 + b.toNat / 2 ^ 7 % 2 * 128 = b.toNat := by omega
  rw [heq, uint8_ofNat_toNat]

/-- Serialize a 1-bit Kopis message polynomial (`Poly (ZMod 2) 256`) into `32` bytes (`8` bits per
byte, LSB-first, matching `serialize_generic::<1>` in `vendor/kopis/src/ser.rs`). -/
def serializeElem1 (f : Poly (ZMod 2) 256) : ByteArr 32 :=
  Vector.ofFn fun idx : Fin 32 =>
    let o := 8 * idx.val
    pack1Byte
      (f.coeff ⟨o, by omega⟩) (f.coeff ⟨o + 1, by omega⟩)
      (f.coeff ⟨o + 2, by omega⟩) (f.coeff ⟨o + 3, by omega⟩)
      (f.coeff ⟨o + 4, by omega⟩) (f.coeff ⟨o + 5, by omega⟩)
      (f.coeff ⟨o + 6, by omega⟩) (f.coeff ⟨o + 7, by omega⟩)

/-- Deserialize `32` bytes into a 1-bit Kopis message polynomial (`Poly (ZMod 2) 256`), matching
`deserialize_generic::<256, 1>` in `vendor/kopis/src/ser.rs`. -/
def deserializeElem1 (bs : ByteArr 32) : Poly (ZMod 2) 256 :=
  ⟨fun idx : Fin 256 =>
    unpack1Bit (bs[idx.val / 8]'(by omega)) ⟨idx.val % 8, Nat.mod_lt _ (by omega)⟩⟩

/-- Exact round-trip: `deserializeElem1 (serializeElem1 f) = f`. -/
theorem deserializeElem1_serializeElem1 (f : Poly (ZMod 2) 256) :
    deserializeElem1 (serializeElem1 f) = f := by
  ext ⟨i, hi⟩
  simp only [deserializeElem1, serializeElem1, Vector.getElem_ofFn]
  rw [unpack1Bit_pack1Byte]
  have hrem : i % 8 = 0 ∨ i % 8 = 1 ∨ i % 8 = 2 ∨ i % 8 = 3 ∨
      i % 8 = 4 ∨ i % 8 = 5 ∨ i % 8 = 6 ∨ i % 8 = 7 := by omega
  rcases hrem with h | h | h | h | h | h | h | h <;> simp only [h] <;> congr 1 <;>
    exact Fin.ext (by dsimp only; omega)

/-- Exact round-trip: `serializeElem1 (deserializeElem1 bs) = bs`. -/
theorem serializeElem1_deserializeElem1 (bs : ByteArr 32) :
    serializeElem1 (deserializeElem1 bs) = bs := by
  apply byteArr_ext
  intro j hj
  simp only [serializeElem1, deserializeElem1, Vector.getElem_ofFn]
  have hdiv0 : 8 * j / 8 = j := by omega
  have hdiv1 : (8 * j + 1) / 8 = j := by omega
  have hdiv2 : (8 * j + 2) / 8 = j := by omega
  have hdiv3 : (8 * j + 3) / 8 = j := by omega
  have hdiv4 : (8 * j + 4) / 8 = j := by omega
  have hdiv5 : (8 * j + 5) / 8 = j := by omega
  have hdiv6 : (8 * j + 6) / 8 = j := by omega
  have hdiv7 : (8 * j + 7) / 8 = j := by omega
  have hmod0 : 8 * j % 8 = 0 := by omega
  have hmod1 : (8 * j + 1) % 8 = 1 := by omega
  have hmod2 : (8 * j + 2) % 8 = 2 := by omega
  have hmod3 : (8 * j + 3) % 8 = 3 := by omega
  have hmod4 : (8 * j + 4) % 8 = 4 := by omega
  have hmod5 : (8 * j + 5) % 8 = 5 := by omega
  have hmod6 : (8 * j + 6) % 8 = 6 := by omega
  have hmod7 : (8 * j + 7) % 8 = 7 := by omega
  simp only [hdiv0, hdiv1, hdiv2, hdiv3, hdiv4, hdiv5, hdiv6, hdiv7,
    hmod0, hmod1, hmod2, hmod3, hmod4, hmod5, hmod6, hmod7]
  exact pack1Byte_unpack1Bit bs[j]

/-- `serializeElem1` is a bijection between `Poly (ZMod 2) 256` and `ByteArr 32`. -/
theorem serializeElem1_bijective : Function.Bijective serializeElem1 :=
  Function.bijective_iff_has_inverse.mpr
    ⟨deserializeElem1, deserializeElem1_serializeElem1, serializeElem1_deserializeElem1⟩

/-! ## Vector, public-key, and ciphertext codecs -/

/-- Helper bound for slicing a length-`ℓ * 320` byte array into `ℓ` chunks of `320` bytes. -/
theorem vec10_idx_lt {ℓ : ℕ} (i : Fin ℓ) (r : Fin 320) :
    i.val * 320 + r.val < ℓ * 320 := by
  have hi := i.isLt
  have hr := r.isLt
  calc i.val * 320 + r.val < i.val * 320 + 320 := Nat.add_lt_add_left hr _
    _ = (i.val + 1) * 320 := by rw [Nat.succ_mul]
    _ ≤ ℓ * 320 := Nat.mul_le_mul_right 320 hi

/-- Serialize a length-`ℓ` vector in `R_10^ℓ` (`VecR (ZMod 1024) 256 ℓ`) into `ℓ * 320` bytes
by concatenating `serializeElem10` across all `ℓ` entries (`Matrix::serialize::<10>` in
`vendor/kopis/src/arithmetic/plain_arith.rs`). -/
def serializeVec10 {ℓ : ℕ} (v : VecR (ZMod 1024) 256 ℓ) : ByteArr (ℓ * 320) :=
  Vector.ofFn fun idx : Fin (ℓ * 320) =>
    (serializeElem10 (v ⟨idx.val / 320, (Nat.div_lt_iff_lt_mul (by omega)).mpr idx.isLt⟩)).get
      ⟨idx.val % 320, Nat.mod_lt _ (by omega)⟩

/-- Deserialize `ℓ * 320` bytes into a length-`ℓ` vector in `R_10^ℓ` (`Matrix::deserialize_10` in
`vendor/kopis/src/arithmetic/plain_arith.rs`). -/
def deserializeVec10 {ℓ : ℕ} (bs : ByteArr (ℓ * 320)) : VecR (ZMod 1024) 256 ℓ :=
  fun i : Fin ℓ =>
    deserializeElem10 (Vector.ofFn fun r : Fin 320 =>
      bs.get ⟨i.val * 320 + r.val, vec10_idx_lt i r⟩)

/-- `Vector.get` agrees with `GetElem` indexing at `i.val`. -/
private theorem vector_get_eq {α : Type*} {n : ℕ} (v : Vector α n) (i : Fin n) :
    v.get i = v[i.val] := rfl

/-- Indexing `Vector.ofFn f` with `Vector.get` recovers `f i`. -/
private theorem vector_get_ofFn {α : Type*} {n : ℕ} (f : Fin n → α) (i : Fin n) :
    (Vector.ofFn f).get i = f i := by
  rw [vector_get_eq, Vector.getElem_ofFn]

/-- Exact round-trip: `deserializeVec10 (serializeVec10 v) = v`. -/
theorem deserializeVec10_serializeVec10 {ℓ : ℕ} (v : VecR (ZMod 1024) 256 ℓ) :
    deserializeVec10 (serializeVec10 v) = v := by
  funext i
  unfold deserializeVec10
  have hchunk :
      (Vector.ofFn fun r : Fin 320 =>
        (serializeVec10 v).get ⟨i.val * 320 + r.val, vec10_idx_lt i r⟩) =
      serializeElem10 (v i) := by
    apply byteArr_ext
    intro r hr
    simp only [Vector.getElem_ofFn]
    unfold serializeVec10
    rw [vector_get_ofFn]
    have hdiv : (i.val * 320 + r) / 320 = i.val := by omega
    have hmod : (i.val * 320 + r) % 320 = r := by omega
    simp only [hdiv, hmod, vector_get_eq]
  rw [hchunk, deserializeElem10_serializeElem10]

/-- Exact round-trip: `serializeVec10 (deserializeVec10 bs) = bs`. -/
theorem serializeVec10_deserializeVec10 {ℓ : ℕ} (bs : ByteArr (ℓ * 320)) :
    serializeVec10 (deserializeVec10 bs) = bs := by
  apply byteArr_ext
  intro idx hidx
  unfold serializeVec10 deserializeVec10
  simp only [Vector.getElem_ofFn]
  rw [serializeElem10_deserializeElem10, vector_get_ofFn, vector_get_eq]
  congr 1
  dsimp only
  omega

/-- `serializeVec10` is a bijection between `VecR (ZMod 1024) 256 ℓ` and `ByteArr (ℓ * 320)`. -/
theorem serializeVec10_bijective (ℓ : ℕ) :
    Function.Bijective (serializeVec10 (ℓ := ℓ)) :=
  Function.bijective_iff_has_inverse.mpr
    ⟨deserializeVec10, deserializeVec10_serializeVec10, serializeVec10_deserializeVec10⟩

/-- Serialize a Kopis-768 public key `(vecB, matSeed)` into `992 = 960 + 32` bytes
(`PkePublicKey::<3>::serialize` in `vendor/kopis/src/pke.rs`). -/
def serializePk768 (pk : VecR (ZMod 1024) 256 3 × ByteArr 32) : ByteArr 992 :=
  concatBytes (serializeVec10 pk.1) pk.2

/-- Deserialize a `992`-byte Kopis-768 public key into `(vecB, matSeed)`
(`PkePublicKey::<3>::from_bytes` in `vendor/kopis/src/pke.rs`). -/
def deserializePk768 (bs : ByteArr 992) : VecR (ZMod 1024) 256 3 × ByteArr 32 :=
  let p := splitBytes (m := 960) (k := 32) bs
  (deserializeVec10 p.1, p.2)

/-- Exact round-trip: `deserializePk768 (serializePk768 pk) = pk`. -/
theorem deserializePk768_serializePk768 (pk : VecR (ZMod 1024) 256 3 × ByteArr 32) :
    deserializePk768 (serializePk768 pk) = pk := by
  unfold deserializePk768 serializePk768
  dsimp only
  rw [splitBytes_concatBytes, deserializeVec10_serializeVec10]

/-- Exact round-trip: `serializePk768 (deserializePk768 bs) = bs`. -/
theorem serializePk768_deserializePk768 (bs : ByteArr 992) :
    serializePk768 (deserializePk768 bs) = bs := by
  unfold serializePk768 deserializePk768
  dsimp only
  rw [serializeVec10_deserializeVec10]
  exact concatBytes_splitBytes (m := 960) (k := 32) bs

/-- **Pass-2 Spec Finding #1 (Kopis-768 public-key bijectivity).** `serializePk768` is a bijection
between `VecR (ZMod 1024) 256 3 × ByteArr 32` and `ByteArr 992`: every `992`-byte string decodes
canonically and re-encodes identically, so no invalid `992`-byte Kopis-768 public key exists. -/
theorem kopis768_every_992_byte_pk_valid :
    Function.Bijective serializePk768 ∧
      (∀ bs : ByteArr 992, serializePk768 (deserializePk768 bs) = bs) :=
  ⟨Function.bijective_iff_has_inverse.mpr
      ⟨deserializePk768, deserializePk768_serializePk768, serializePk768_deserializePk768⟩,
   serializePk768_deserializePk768⟩

/-- Serialize a Kopis-1024 public key `(vecB, matSeed)` into `1312 = 1280 + 32` bytes
(`PkePublicKey::<4>::serialize` in `vendor/kopis/src/pke.rs`). -/
def serializePk1024 (pk : VecR (ZMod 1024) 256 4 × ByteArr 32) : ByteArr 1312 :=
  concatBytes (serializeVec10 pk.1) pk.2

/-- Deserialize a `1312`-byte Kopis-1024 public key into `(vecB, matSeed)`
(`PkePublicKey::<4>::from_bytes` in `vendor/kopis/src/pke.rs`). -/
def deserializePk1024 (bs : ByteArr 1312) : VecR (ZMod 1024) 256 4 × ByteArr 32 :=
  let p := splitBytes (m := 1280) (k := 32) bs
  (deserializeVec10 p.1, p.2)

/-- Exact round-trip: `deserializePk1024 (serializePk1024 pk) = pk`. -/
theorem deserializePk1024_serializePk1024 (pk : VecR (ZMod 1024) 256 4 × ByteArr 32) :
    deserializePk1024 (serializePk1024 pk) = pk := by
  unfold deserializePk1024 serializePk1024
  dsimp only
  rw [splitBytes_concatBytes, deserializeVec10_serializeVec10]

/-- Exact round-trip: `serializePk1024 (deserializePk1024 bs) = bs`. -/
theorem serializePk1024_deserializePk1024 (bs : ByteArr 1312) :
    serializePk1024 (deserializePk1024 bs) = bs := by
  unfold serializePk1024 deserializePk1024
  dsimp only
  rw [serializeVec10_deserializeVec10]
  exact concatBytes_splitBytes (m := 1280) (k := 32) bs

/-- **Pass-2 Spec Finding #1 (Kopis-1024 public-key bijectivity).** `serializePk1024` is a bijection
between `VecR (ZMod 1024) 256 4 × ByteArr 32` and `ByteArr 1312`: every `1312`-byte string decodes
canonically and re-encodes identically, so no invalid `1312`-byte Kopis-1024 public key exists. -/
theorem kopis1024_every_1312_byte_pk_valid :
    Function.Bijective serializePk1024 ∧
      (∀ bs : ByteArr 1312, serializePk1024 (deserializePk1024 bs) = bs) :=
  ⟨Function.bijective_iff_has_inverse.mpr
      ⟨deserializePk1024, deserializePk1024_serializePk1024, serializePk1024_deserializePk1024⟩,
   serializePk1024_deserializePk1024⟩

/-- Serialize a Kopis-768 ciphertext `(b', cm)` into `1088 = 960 + 128` bytes
(`encrypt_deterministic::<3, 8, 4>` in `vendor/kopis/src/pke.rs`). -/
def serializeCt768 (ct : PkeCiphertext xiphos768Params) : ByteArr 1088 :=
  concatBytes (m := 3 * 320) (k := 128) (serializeVec10 (ℓ := 3) ct.vecBPrime) (serializeElem4 ct.cm)

/-- Deserialize a `1088`-byte Kopis-768 ciphertext into `PkeCiphertext xiphos768Params`
(`decrypt::<3, 4>` in `vendor/kopis/src/pke.rs`). -/
def deserializeCt768 (bs : ByteArr 1088) : PkeCiphertext xiphos768Params :=
  let p := splitBytes (m := 3 * 320) (k := 128) bs
  { vecBPrime := deserializeVec10 (ℓ := 3) p.1, cm := deserializeElem4 p.2 }

/-- Exact round-trip: `deserializeCt768 (serializeCt768 ct) = ct`. -/
theorem deserializeCt768_serializeCt768 (ct : PkeCiphertext xiphos768Params) :
    deserializeCt768 (serializeCt768 ct) = ct := by
  cases ct with
  | mk bprime cm =>
    unfold deserializeCt768 serializeCt768
    dsimp only
    rw [splitBytes_concatBytes (m := 3 * 320) (k := 128)]
    have hb : deserializeVec10 (ℓ := 3) (serializeVec10 (ℓ := 3) bprime) = bprime :=
      deserializeVec10_serializeVec10 (ℓ := 3) bprime
    have hc : deserializeElem4 (serializeElem4 cm) = cm :=
      deserializeElem4_serializeElem4 cm
    exact congrArg₂ PkeCiphertext.mk hb hc

/-- Exact round-trip: `serializeCt768 (deserializeCt768 bs) = bs`. -/
theorem serializeCt768_deserializeCt768 (bs : ByteArr 1088) :
    serializeCt768 (deserializeCt768 bs) = bs := by
  unfold serializeCt768 deserializeCt768
  dsimp only
  rw [serializeVec10_deserializeVec10 (ℓ := 3), serializeElem4_deserializeElem4]
  exact concatBytes_splitBytes (m := 3 * 320) (k := 128) bs

/-- `serializeCt768` is a bijection between `PkeCiphertext xiphos768Params` and `ByteArr 1088`. -/
theorem serializeCt768_bijective : Function.Bijective serializeCt768 :=
  Function.bijective_iff_has_inverse.mpr
    ⟨deserializeCt768, deserializeCt768_serializeCt768, serializeCt768_deserializeCt768⟩

/-- Serialize a Kopis-1024 ciphertext `(b', cm)` into `1472 = 1280 + 192` bytes
(`encrypt_deterministic::<4, 6, 6>` in `vendor/kopis/src/pke.rs`). -/
def serializeCt1024 (ct : PkeCiphertext xiphos1024Params) : ByteArr 1472 :=
  concatBytes (m := 4 * 320) (k := 192) (serializeVec10 (ℓ := 4) ct.vecBPrime) (serializeElem6 ct.cm)

/-- Deserialize a `1472`-byte Kopis-1024 ciphertext into `PkeCiphertext xiphos1024Params`
(`decrypt::<4, 6>` in `vendor/kopis/src/pke.rs`). -/
def deserializeCt1024 (bs : ByteArr 1472) : PkeCiphertext xiphos1024Params :=
  let p := splitBytes (m := 4 * 320) (k := 192) bs
  { vecBPrime := deserializeVec10 (ℓ := 4) p.1, cm := deserializeElem6 p.2 }

/-- Exact round-trip: `deserializeCt1024 (serializeCt1024 ct) = ct`. -/
theorem deserializeCt1024_serializeCt1024 (ct : PkeCiphertext xiphos1024Params) :
    deserializeCt1024 (serializeCt1024 ct) = ct := by
  cases ct with
  | mk bprime cm =>
    unfold deserializeCt1024 serializeCt1024
    dsimp only
    rw [splitBytes_concatBytes (m := 4 * 320) (k := 192)]
    have hb : deserializeVec10 (ℓ := 4) (serializeVec10 (ℓ := 4) bprime) = bprime :=
      deserializeVec10_serializeVec10 (ℓ := 4) bprime
    have hc : deserializeElem6 (serializeElem6 cm) = cm :=
      deserializeElem6_serializeElem6 cm
    exact congrArg₂ PkeCiphertext.mk hb hc

/-- Exact round-trip: `serializeCt1024 (deserializeCt1024 bs) = bs`. -/
theorem serializeCt1024_deserializeCt1024 (bs : ByteArr 1472) :
    serializeCt1024 (deserializeCt1024 bs) = bs := by
  unfold serializeCt1024 deserializeCt1024
  dsimp only
  rw [serializeVec10_deserializeVec10 (ℓ := 4), serializeElem6_deserializeElem6]
  exact concatBytes_splitBytes (m := 4 * 320) (k := 192) bs

/-- `serializeCt1024` is a bijection between `PkeCiphertext xiphos1024Params` and `ByteArr 1472`. -/
theorem serializeCt1024_bijective : Function.Bijective serializeCt1024 :=
  Function.bijective_iff_has_inverse.mpr
    ⟨deserializeCt1024, deserializeCt1024_serializeCt1024, serializeCt1024_deserializeCt1024⟩

end Xiphos.Kopis
