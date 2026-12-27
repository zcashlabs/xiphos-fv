module

public import Xiphos.Kopis.PKE
public import Xiphos.Kopis.Ring
public import Xiphos.Params

@[expose] public section

/-!
# Kopis exact bit-packing serialization and public-key bijectivity

Formalizes the little-endian bit-packing codecs from `vendor/kopis/src/ser.rs` and
`arithmetic/plain_arith.rs` and proves bijectivity for every width and composite wire format:

* `ByteArr len` (`Vector UInt8 len`, definitionally `Xiphos.Spec.Bytes len`) with bijective
  `concatBytes` / `splitBytes`.
* 10-bit (`320` B), 4-bit (`128` B), 6-bit (`192` B), and 1-bit (`32` B) polynomial codecs.
* Vectors (`serializeVec10`/`deserializeVec10`), public keys (`992` B / `1312` B), and ciphertexts
  (`1088` B / `1472` B).
* **Pass-2 Spec Finding #1** (`kopis768_every_992_byte_pk_valid`,
  `kopis1024_every_1312_byte_pk_valid`): every `992`-byte string is a valid Kopis-768 public key,
  and every `1312`-byte string is a valid Kopis-1024 public key.
-/

namespace Xiphos.Kopis

/-! ## Fixed-length byte arrays, concatenation, and splitting -/

/-- Fixed-length byte array matching `Xiphos.Spec.Bytes len`. -/
abbrev ByteArr (len : ℕ) : Type := Vector UInt8 len

/-- Extensionality for `ByteArr`. -/
theorem byteArr_ext {len : ℕ} {a b : ByteArr len}
    (h : ∀ (i : ℕ) (hi : i < len), a[i] = b[i]) : a = b := Vector.ext h

private theorem toNat_ofNat_of_lt {x : ℕ} (hx : x < 256) : (UInt8.ofNat x).toNat = x := by
  change (BitVec.ofNat 8 x).toNat = x; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx]

private theorem uint8_toNat_lt (b : UInt8) : b.toNat < 256 := b.toBitVec.isLt
private theorem uint8_ofNat_toNat (b : UInt8) : UInt8.ofNat b.toNat = b := UInt8.ofNat_toNat

private theorem mul_add_div_of_lt {m g r : ℕ} (hm : 0 < m) (hr : r < m) :
    (m * g + r) / m = g := by
  rw [Nat.mul_add_div hm, Nat.div_eq_of_lt hr, Nat.add_zero]

private theorem mul_add_mod_of_lt {m g r : ℕ} (hr : r < m) : (m * g + r) % m = r := by
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr]

private theorem zmod_natCast_eq_of_val {m n : ℕ} {d : ZMod m} [NeZero m] (h : n = d.val) :
    (n : ZMod m) = d := h ▸ ZMod.natCast_zmod_val d

private theorem uint8_ofNat_eq_of_toNat {n : ℕ} {b : UInt8} (h : n = b.toNat) :
    UInt8.ofNat n = b := h ▸ uint8_ofNat_toNat b

private theorem bijective_of_inv {α β : Type*} (f : α → β) (g : β → α)
    (hl : ∀ x, g (f x) = x) (hr : ∀ y, f (g y) = y) : Function.Bijective f :=
  Function.bijective_iff_has_inverse.mpr ⟨g, hl, hr⟩

/-- Concatenate `a : ByteArr m` and `b : ByteArr k`. -/
def concatBytes {m k : ℕ} (a : ByteArr m) (b : ByteArr k) : ByteArr (m + k) :=
  Vector.ofFn fun i : Fin (m + k) =>
    if h : i.val < m then a[i.val]'h else b[i.val - m]'(by omega)

/-- Split `ab : ByteArr (m + k)` into its `m`-byte prefix and `k`-byte suffix. -/
def splitBytes {m k : ℕ} (ab : ByteArr (m + k)) : ByteArr m × ByteArr k :=
  (Vector.ofFn fun i : Fin m => ab[i.val]'(by omega),
   Vector.ofFn fun j : Fin k => ab[m + j.val]'(by omega))

/-- Splitting a concatenated byte array recovers the original pair. -/
theorem splitBytes_concatBytes {m k : ℕ} (a : ByteArr m) (b : ByteArr k) :
    splitBytes (concatBytes a b) = (a, b) := by
  ext i hi <;> simp [splitBytes, concatBytes]

/-- Concatenating a split byte array recovers the original array. -/
theorem concatBytes_splitBytes {m k : ℕ} (ab : ByteArr (m + k)) :
    let p := splitBytes ab
    concatBytes p.1 p.2 = ab := by
  apply byteArr_ext; intro i hi
  simp only [concatBytes, splitBytes, Vector.getElem_ofFn]
  split_ifs with h
  · rfl
  · congr 1; omega

/-! ## 10-bit coefficient packing (`R10`: `256 × 10` bits = `320` bytes) -/

/-- Pack 4 coefficients of 10 bits into 5 bytes (`serialize_10` in `ser.rs`). -/
def pack10Group (d0 d1 d2 d3 : ZMod 1024) (r : Fin 5) : UInt8 :=
  match r.val with
  | 0 => UInt8.ofNat (d0.val % 256)
  | 1 => UInt8.ofNat (d0.val / 256 + (d1.val % 64) * 4)
  | 2 => UInt8.ofNat (d1.val / 64 + (d2.val % 16) * 16)
  | 3 => UInt8.ofNat (d2.val / 16 + (d3.val % 4) * 64)
  | _ => UInt8.ofNat (d3.val / 4)

/-- Unpack 5 bytes into 4 coefficients in `ZMod 1024` (`deserialize_10` in `ser.rs`). -/
def unpack10Group (b0 b1 b2 b3 b4 : UInt8) (q : Fin 4) : ZMod 1024 :=
  match q.val with
  | 0 => ((b0.toNat + (b1.toNat % 4) * 256 : ℕ) : ZMod 1024)
  | 1 => ((b1.toNat / 4 + (b2.toNat % 16) * 64 : ℕ) : ZMod 1024)
  | 2 => ((b2.toNat / 16 + (b3.toNat % 64) * 16 : ℕ) : ZMod 1024)
  | _ => ((b3.toNat / 64 + b4.toNat * 4 : ℕ) : ZMod 1024)

/-- Exact 4-coefficient ↔ 5-byte round-trip (`unpack10Group ∘ pack10Group = id`). -/
theorem unpack10Group_pack10Group (d0 d1 d2 d3 : ZMod 1024) (q : Fin 4) :
    unpack10Group
      (pack10Group d0 d1 d2 d3 ⟨0, by omega⟩) (pack10Group d0 d1 d2 d3 ⟨1, by omega⟩)
      (pack10Group d0 d1 d2 d3 ⟨2, by omega⟩) (pack10Group d0 d1 d2 d3 ⟨3, by omega⟩)
      (pack10Group d0 d1 d2 d3 ⟨4, by omega⟩) q =
    match q.val with | 0 => d0 | 1 => d1 | 2 => d2 | _ => d3 := by
  have := d0.val_lt; have := d1.val_lt; have := d2.val_lt; have := d3.val_lt
  unfold unpack10Group pack10Group
  simp only [toNat_ofNat_of_lt (by omega : d0.val % 256 < 256),
    toNat_ofNat_of_lt (by omega : d0.val / 256 + (d1.val % 64) * 4 < 256),
    toNat_ofNat_of_lt (by omega : d1.val / 64 + (d2.val % 16) * 16 < 256),
    toNat_ofNat_of_lt (by omega : d2.val / 16 + (d3.val % 4) * 64 < 256),
    toNat_ofNat_of_lt (by omega : d3.val / 4 < 256)]
  fin_cases q <;> (simp only; exact zmod_natCast_eq_of_val (by omega))

/-- Exact 5-byte ↔ 4-coefficient round-trip (`pack10Group ∘ unpack10Group = id`). -/
theorem pack10Group_unpack10Group (b0 b1 b2 b3 b4 : UInt8) (r : Fin 5) :
    pack10Group
      (unpack10Group b0 b1 b2 b3 b4 ⟨0, by omega⟩) (unpack10Group b0 b1 b2 b3 b4 ⟨1, by omega⟩)
      (unpack10Group b0 b1 b2 b3 b4 ⟨2, by omega⟩) (unpack10Group b0 b1 b2 b3 b4 ⟨3, by omega⟩) r =
    match r.val with | 0 => b0 | 1 => b1 | 2 => b2 | 3 => b3 | _ => b4 := by
  have := uint8_toNat_lt b0; have := uint8_toNat_lt b1; have := uint8_toNat_lt b2
  have := uint8_toNat_lt b3; have := uint8_toNat_lt b4
  unfold pack10Group unpack10Group
  simp only [ZMod.val_natCast_of_lt (by omega : b0.toNat + (b1.toNat % 4) * 256 < 1024),
    ZMod.val_natCast_of_lt (by omega : b1.toNat / 4 + (b2.toNat % 16) * 64 < 1024),
    ZMod.val_natCast_of_lt (by omega : b2.toNat / 16 + (b3.toNat % 64) * 16 < 1024),
    ZMod.val_natCast_of_lt (by omega : b3.toNat / 64 + b4.toNat * 4 < 1024)]
  fin_cases r <;> (simp only; exact uint8_ofNat_eq_of_toNat (by omega))

/-- Serialize `Poly (ZMod 1024) 256` into `320` bytes (`serialize_10` in `ser.rs`). -/
def serializeElem10 (f : Poly (ZMod 1024) 256) : ByteArr 320 :=
  Vector.ofFn fun idx : Fin 320 =>
    let g := idx.val / 5
    pack10Group (f.coeff ⟨4 * g, by omega⟩) (f.coeff ⟨4 * g + 1, by omega⟩)
      (f.coeff ⟨4 * g + 2, by omega⟩) (f.coeff ⟨4 * g + 3, by omega⟩)
      ⟨idx.val % 5, Nat.mod_lt _ (by omega)⟩

/-- Deserialize `320` bytes into `Poly (ZMod 1024) 256` (`deserialize_10` in `ser.rs`). -/
def deserializeElem10 (bs : ByteArr 320) : Poly (ZMod 1024) 256 :=
  ⟨fun idx : Fin 256 =>
    let g := idx.val / 4
    unpack10Group (bs[5 * g]'(by omega)) (bs[5 * g + 1]'(by omega))
      (bs[5 * g + 2]'(by omega)) (bs[5 * g + 3]'(by omega)) (bs[5 * g + 4]'(by omega))
      ⟨idx.val % 4, Nat.mod_lt _ (by omega)⟩⟩

/-- Exact round-trip: `deserializeElem10 (serializeElem10 f) = f`. -/
theorem deserializeElem10_serializeElem10 (f : Poly (ZMod 1024) 256) :
    deserializeElem10 (serializeElem10 f) = f := by
  ext ⟨i, hi⟩
  simp (disch := omega) only [deserializeElem10, serializeElem10, Vector.getElem_ofFn,
    Nat.mul_div_right, mul_add_div_of_lt (m := 5), Nat.mul_mod_right, mul_add_mod_of_lt (m := 5),
    unpack10Group_pack10Group]
  rcases (by omega : i % 4 = 0 ∨ i % 4 = 1 ∨ i % 4 = 2 ∨ i % 4 = 3) with h | h | h | h <;>
    (simp only [h]; congr 1; exact Fin.ext (by dsimp only; omega))

/-- Exact round-trip: `serializeElem10 (deserializeElem10 bs) = bs`. -/
theorem serializeElem10_deserializeElem10 (bs : ByteArr 320) :
    serializeElem10 (deserializeElem10 bs) = bs := by
  apply byteArr_ext; intro j hj
  simp (disch := omega) only [serializeElem10, deserializeElem10, Vector.getElem_ofFn,
    Nat.mul_div_right, mul_add_div_of_lt (m := 4), Nat.mul_mod_right, mul_add_mod_of_lt (m := 4),
    pack10Group_unpack10Group]
  rcases (by omega : j % 5 = 0 ∨ j % 5 = 1 ∨ j % 5 = 2 ∨ j % 5 = 3 ∨ j % 5 = 4) with
    h | h | h | h | h <;> (simp only [h]; congr 1; omega)

/-- `serializeElem10` is a bijection between `Poly (ZMod 1024) 256` and `ByteArr 320`. -/
theorem serializeElem10_bijective : Function.Bijective serializeElem10 :=
  bijective_of_inv _ _ deserializeElem10_serializeElem10 serializeElem10_deserializeElem10

/-! ## 4-bit coefficient packing (`R4`, Kopis-768 `cm`: `256 × 4` bits = `128` bytes) -/

/-- Serialize `Poly (ZMod 16) 256` into `128` bytes (`serialize_generic::<4>` in `ser.rs`). -/
def serializeElem4 (f : Poly (ZMod 16) 256) : ByteArr 128 :=
  Vector.ofFn fun idx : Fin 128 =>
    UInt8.ofNat ((f.coeff ⟨2 * idx.val, by omega⟩).val +
      (f.coeff ⟨2 * idx.val + 1, by omega⟩).val * 16)

/-- Deserialize `128` bytes into `Poly (ZMod 16) 256` (`deserialize_generic::<256, 4>`). -/
def deserializeElem4 (bs : ByteArr 128) : Poly (ZMod 16) 256 :=
  ⟨fun idx : Fin 256 =>
    let b := (bs[idx.val / 2]'(by omega)).toNat
    if idx.val % 2 = 0 then ((b % 16 : ℕ) : ZMod 16) else ((b / 16 : ℕ) : ZMod 16)⟩

/-- Exact round-trip: `deserializeElem4 (serializeElem4 f) = f`. -/
theorem deserializeElem4_serializeElem4 (f : Poly (ZMod 16) 256) :
    deserializeElem4 (serializeElem4 f) = f := by
  ext ⟨i, hi⟩
  simp only [deserializeElem4, serializeElem4, Vector.getElem_ofFn]
  have := (f.coeff ⟨2 * (i / 2), by omega⟩).val_lt
  have := (f.coeff ⟨2 * (i / 2) + 1, by omega⟩).val_lt
  rw [toNat_ofNat_of_lt (by omega)]
  split_ifs
  · rw [show ((f.coeff ⟨2 * (i / 2), by omega⟩).val +
        (f.coeff ⟨2 * (i / 2) + 1, by omega⟩).val * 16) % 16 =
        (f.coeff ⟨2 * (i / 2), by omega⟩).val by omega, ZMod.natCast_zmod_val]
    congr 1; exact Fin.ext (by dsimp only; omega)
  · rw [show ((f.coeff ⟨2 * (i / 2), by omega⟩).val +
        (f.coeff ⟨2 * (i / 2) + 1, by omega⟩).val * 16) / 16 =
        (f.coeff ⟨2 * (i / 2) + 1, by omega⟩).val by omega, ZMod.natCast_zmod_val]
    congr 1; exact Fin.ext (by dsimp only; omega)

/-- Exact round-trip: `serializeElem4 (deserializeElem4 bs) = bs`. -/
theorem serializeElem4_deserializeElem4 (bs : ByteArr 128) :
    serializeElem4 (deserializeElem4 bs) = bs := by
  apply byteArr_ext; intro j hj
  simp (disch := omega) only [serializeElem4, deserializeElem4, Vector.getElem_ofFn,
    Nat.mul_div_right, mul_add_div_of_lt (m := 2), Nat.mul_mod_right, mul_add_mod_of_lt (m := 2),
    ↓reduceIte, show (1 : ℕ) ≠ 0 by omega]
  have := uint8_toNat_lt bs[j]
  rw [ZMod.val_natCast_of_lt (by omega : bs[j].toNat % 16 < 16),
    ZMod.val_natCast_of_lt (by omega : bs[j].toNat / 16 < 16)]
  exact uint8_ofNat_eq_of_toNat (by omega)

/-- `serializeElem4` is a bijection between `Poly (ZMod 16) 256` and `ByteArr 128`. -/
theorem serializeElem4_bijective : Function.Bijective serializeElem4 :=
  bijective_of_inv _ _ deserializeElem4_serializeElem4 serializeElem4_deserializeElem4

/-! ## 6-bit coefficient packing (`R6`, Kopis-1024 `cm`: `256 × 6` bits = `192` bytes) -/

/-- Pack 4 coefficients of 6 bits into 3 bytes (`serialize_generic::<6>` in `ser.rs`). -/
def pack6Group (d0 d1 d2 d3 : ZMod 64) (r : Fin 3) : UInt8 :=
  match r.val with
  | 0 => UInt8.ofNat (d0.val + (d1.val % 4) * 64)
  | 1 => UInt8.ofNat (d1.val / 4 + (d2.val % 16) * 16)
  | _ => UInt8.ofNat (d2.val / 16 + d3.val * 4)

/-- Unpack 3 bytes into 4 coefficients in `ZMod 64` (`deserialize_generic::<256, 6>`). -/
def unpack6Group (b0 b1 b2 : UInt8) (q : Fin 4) : ZMod 64 :=
  match q.val with
  | 0 => ((b0.toNat % 64 : ℕ) : ZMod 64)
  | 1 => ((b0.toNat / 64 + (b1.toNat % 16) * 4 : ℕ) : ZMod 64)
  | 2 => ((b1.toNat / 16 + (b2.toNat % 4) * 16 : ℕ) : ZMod 64)
  | _ => ((b2.toNat / 4 : ℕ) : ZMod 64)

/-- Exact 4-coefficient ↔ 3-byte round-trip (`unpack6Group ∘ pack6Group = id`). -/
theorem unpack6Group_pack6Group (d0 d1 d2 d3 : ZMod 64) (q : Fin 4) :
    unpack6Group
      (pack6Group d0 d1 d2 d3 ⟨0, by omega⟩) (pack6Group d0 d1 d2 d3 ⟨1, by omega⟩)
      (pack6Group d0 d1 d2 d3 ⟨2, by omega⟩) q =
    match q.val with | 0 => d0 | 1 => d1 | 2 => d2 | _ => d3 := by
  have := d0.val_lt; have := d1.val_lt; have := d2.val_lt; have := d3.val_lt
  unfold unpack6Group pack6Group
  simp only [toNat_ofNat_of_lt (by omega : d0.val + (d1.val % 4) * 64 < 256),
    toNat_ofNat_of_lt (by omega : d1.val / 4 + (d2.val % 16) * 16 < 256),
    toNat_ofNat_of_lt (by omega : d2.val / 16 + d3.val * 4 < 256)]
  fin_cases q <;> (simp only; exact zmod_natCast_eq_of_val (by omega))

/-- Exact 3-byte ↔ 4-coefficient round-trip (`pack6Group ∘ unpack6Group = id`). -/
theorem pack6Group_unpack6Group (b0 b1 b2 : UInt8) (r : Fin 3) :
    pack6Group
      (unpack6Group b0 b1 b2 ⟨0, by omega⟩) (unpack6Group b0 b1 b2 ⟨1, by omega⟩)
      (unpack6Group b0 b1 b2 ⟨2, by omega⟩) (unpack6Group b0 b1 b2 ⟨3, by omega⟩) r =
    match r.val with | 0 => b0 | 1 => b1 | _ => b2 := by
  have := uint8_toNat_lt b0; have := uint8_toNat_lt b1; have := uint8_toNat_lt b2
  unfold pack6Group unpack6Group
  simp only [ZMod.val_natCast_of_lt (by omega : b0.toNat % 64 < 64),
    ZMod.val_natCast_of_lt (by omega : b0.toNat / 64 + (b1.toNat % 16) * 4 < 64),
    ZMod.val_natCast_of_lt (by omega : b1.toNat / 16 + (b2.toNat % 4) * 16 < 64),
    ZMod.val_natCast_of_lt (by omega : b2.toNat / 4 < 64)]
  fin_cases r <;> (simp only; exact uint8_ofNat_eq_of_toNat (by omega))

/-- Serialize `Poly (ZMod 64) 256` into `192` bytes (`serialize_generic::<6>` in `ser.rs`). -/
def serializeElem6 (f : Poly (ZMod 64) 256) : ByteArr 192 :=
  Vector.ofFn fun idx : Fin 192 =>
    let g := idx.val / 3
    pack6Group (f.coeff ⟨4 * g, by omega⟩) (f.coeff ⟨4 * g + 1, by omega⟩)
      (f.coeff ⟨4 * g + 2, by omega⟩) (f.coeff ⟨4 * g + 3, by omega⟩)
      ⟨idx.val % 3, Nat.mod_lt _ (by omega)⟩

/-- Deserialize `192` bytes into `Poly (ZMod 64) 256` (`deserialize_generic::<256, 6>`). -/
def deserializeElem6 (bs : ByteArr 192) : Poly (ZMod 64) 256 :=
  ⟨fun idx : Fin 256 =>
    let g := idx.val / 4
    unpack6Group (bs[3 * g]'(by omega)) (bs[3 * g + 1]'(by omega)) (bs[3 * g + 2]'(by omega))
      ⟨idx.val % 4, Nat.mod_lt _ (by omega)⟩⟩

/-- Exact round-trip: `deserializeElem6 (serializeElem6 f) = f`. -/
theorem deserializeElem6_serializeElem6 (f : Poly (ZMod 64) 256) :
    deserializeElem6 (serializeElem6 f) = f := by
  ext ⟨i, hi⟩
  simp (disch := omega) only [deserializeElem6, serializeElem6, Vector.getElem_ofFn,
    Nat.mul_div_right, mul_add_div_of_lt (m := 3), Nat.mul_mod_right, mul_add_mod_of_lt (m := 3),
    unpack6Group_pack6Group]
  rcases (by omega : i % 4 = 0 ∨ i % 4 = 1 ∨ i % 4 = 2 ∨ i % 4 = 3) with h | h | h | h <;>
    (simp only [h]; congr 1; exact Fin.ext (by dsimp only; omega))

/-- Exact round-trip: `serializeElem6 (deserializeElem6 bs) = bs`. -/
theorem serializeElem6_deserializeElem6 (bs : ByteArr 192) :
    serializeElem6 (deserializeElem6 bs) = bs := by
  apply byteArr_ext; intro j hj
  simp (disch := omega) only [serializeElem6, deserializeElem6, Vector.getElem_ofFn,
    Nat.mul_div_right, mul_add_div_of_lt (m := 4), Nat.mul_mod_right, mul_add_mod_of_lt (m := 4),
    pack6Group_unpack6Group]
  rcases (by omega : j % 3 = 0 ∨ j % 3 = 1 ∨ j % 3 = 2) with h | h | h <;>
    (simp only [h]; congr 1; omega)

/-- `serializeElem6` is a bijection between `Poly (ZMod 64) 256` and `ByteArr 192`. -/
theorem serializeElem6_bijective : Function.Bijective serializeElem6 :=
  bijective_of_inv _ _ deserializeElem6_serializeElem6 serializeElem6_deserializeElem6

/-! ## 1-bit message packing (`R1`: `256 × 1` bit = `32` bytes) -/

/-- Pack `8` message bits into one little-endian byte (`serialize_generic::<1>` in `ser.rs`). -/
def pack1Byte (d0 d1 d2 d3 d4 d5 d6 d7 : ZMod 2) : UInt8 :=
  UInt8.ofNat (d0.val + d1.val * 2 + d2.val * 4 + d3.val * 8 +
    d4.val * 16 + d5.val * 32 + d6.val * 64 + d7.val * 128)

/-- Extract bit `k : Fin 8` from byte `b` as `ZMod 2` (`deserialize_generic::<256, 1>`). -/
def unpack1Bit (b : UInt8) (k : Fin 8) : ZMod 2 := (((b.toNat / 2 ^ k.val) % 2 : ℕ) : ZMod 2)

/-- Exact 8-bit ↔ 1-byte round-trip (`unpack1Bit ∘ pack1Byte = id`). -/
theorem unpack1Bit_pack1Byte (d0 d1 d2 d3 d4 d5 d6 d7 : ZMod 2) (k : Fin 8) :
    unpack1Bit (pack1Byte d0 d1 d2 d3 d4 d5 d6 d7) k =
    match k.val with
    | 0 => d0 | 1 => d1 | 2 => d2 | 3 => d3 | 4 => d4 | 5 => d5 | 6 => d6 | _ => d7 := by
  have := d0.val_lt; have := d1.val_lt; have := d2.val_lt; have := d3.val_lt
  have := d4.val_lt; have := d5.val_lt; have := d6.val_lt; have := d7.val_lt
  unfold unpack1Bit pack1Byte
  rw [toNat_ofNat_of_lt (by omega)]
  fin_cases k <;> (simp only; exact zmod_natCast_eq_of_val (by omega))

/-- Exact 1-byte ↔ 8-bit round-trip (`pack1Byte ∘ unpack1Bit = id`). -/
theorem pack1Byte_unpack1Bit (b : UInt8) :
    pack1Byte
      (unpack1Bit b ⟨0, by omega⟩) (unpack1Bit b ⟨1, by omega⟩)
      (unpack1Bit b ⟨2, by omega⟩) (unpack1Bit b ⟨3, by omega⟩)
      (unpack1Bit b ⟨4, by omega⟩) (unpack1Bit b ⟨5, by omega⟩)
      (unpack1Bit b ⟨6, by omega⟩) (unpack1Bit b ⟨7, by omega⟩) = b := by
  have := uint8_toNat_lt b
  unfold pack1Byte unpack1Bit
  simp only [ZMod.val_natCast_of_lt (Nat.mod_lt _ (by omega : 0 < 2))]
  exact uint8_ofNat_eq_of_toNat (by omega)

/-- Serialize `Poly (ZMod 2) 256` into `32` bytes (`serialize_generic::<1>` in `ser.rs`). -/
def serializeElem1 (f : Poly (ZMod 2) 256) : ByteArr 32 :=
  Vector.ofFn fun idx : Fin 32 =>
    let o := 8 * idx.val
    pack1Byte (f.coeff ⟨o, by omega⟩) (f.coeff ⟨o + 1, by omega⟩)
      (f.coeff ⟨o + 2, by omega⟩) (f.coeff ⟨o + 3, by omega⟩)
      (f.coeff ⟨o + 4, by omega⟩) (f.coeff ⟨o + 5, by omega⟩)
      (f.coeff ⟨o + 6, by omega⟩) (f.coeff ⟨o + 7, by omega⟩)

/-- Deserialize `32` bytes into `Poly (ZMod 2) 256` (`deserialize_generic::<256, 1>`). -/
def deserializeElem1 (bs : ByteArr 32) : Poly (ZMod 2) 256 :=
  ⟨fun idx : Fin 256 =>
    unpack1Bit (bs[idx.val / 8]'(by omega)) ⟨idx.val % 8, Nat.mod_lt _ (by omega)⟩⟩

/-- Exact round-trip: `deserializeElem1 (serializeElem1 f) = f`. -/
theorem deserializeElem1_serializeElem1 (f : Poly (ZMod 2) 256) :
    deserializeElem1 (serializeElem1 f) = f := by
  ext ⟨i, hi⟩
  simp only [deserializeElem1, serializeElem1, Vector.getElem_ofFn, unpack1Bit_pack1Byte]
  rcases (by omega : i % 8 = 0 ∨ i % 8 = 1 ∨ i % 8 = 2 ∨ i % 8 = 3 ∨
      i % 8 = 4 ∨ i % 8 = 5 ∨ i % 8 = 6 ∨ i % 8 = 7) with h | h | h | h | h | h | h | h <;>
    (simp only [h]; congr 1; exact Fin.ext (by dsimp only; omega))

/-- Exact round-trip: `serializeElem1 (deserializeElem1 bs) = bs`. -/
theorem serializeElem1_deserializeElem1 (bs : ByteArr 32) :
    serializeElem1 (deserializeElem1 bs) = bs := by
  apply byteArr_ext; intro j hj
  simp (disch := omega) only [serializeElem1, deserializeElem1, Vector.getElem_ofFn,
    Nat.mul_div_right, mul_add_div_of_lt (m := 8), Nat.mul_mod_right, mul_add_mod_of_lt (m := 8),
    pack1Byte_unpack1Bit]

/-- `serializeElem1` is a bijection between `Poly (ZMod 2) 256` and `ByteArr 32`. -/
theorem serializeElem1_bijective : Function.Bijective serializeElem1 :=
  bijective_of_inv _ _ deserializeElem1_serializeElem1 serializeElem1_deserializeElem1

/-! ## Vector, public-key, and ciphertext codecs -/

/-- Index bound for slicing a length-`ℓ * 320` byte array into `ℓ` chunks of `320` bytes. -/
theorem vec10_idx_lt {ℓ : ℕ} (i : Fin ℓ) (r : Fin 320) : i.val * 320 + r.val < ℓ * 320 := by
  have hi := i.isLt; have hr := r.isLt
  calc i.val * 320 + r.val < (i.val + 1) * 320 := by rw [Nat.succ_mul]; omega
    _ ≤ ℓ * 320 := Nat.mul_le_mul_right 320 hi

/-- Serialize `VecR (ZMod 1024) 256 ℓ` into `ℓ * 320` bytes (`Matrix::serialize::<10>`). -/
def serializeVec10 {ℓ : ℕ} (v : VecR (ZMod 1024) 256 ℓ) : ByteArr (ℓ * 320) :=
  Vector.ofFn fun idx : Fin (ℓ * 320) =>
    (serializeElem10 (v ⟨idx.val / 320, (Nat.div_lt_iff_lt_mul (by omega)).mpr idx.isLt⟩)).get
      ⟨idx.val % 320, Nat.mod_lt _ (by omega)⟩

/-- Deserialize `ℓ * 320` bytes into `VecR (ZMod 1024) 256 ℓ` (`Matrix::deserialize_10`). -/
def deserializeVec10 {ℓ : ℕ} (bs : ByteArr (ℓ * 320)) : VecR (ZMod 1024) 256 ℓ :=
  fun i : Fin ℓ =>
    deserializeElem10 (Vector.ofFn fun r : Fin 320 =>
      bs.get ⟨i.val * 320 + r.val, vec10_idx_lt i r⟩)

private theorem vector_get_eq {α : Type*} {n : ℕ} (v : Vector α n) (i : Fin n) :
    v.get i = v[i.val] := rfl

/-- Exact round-trip: `deserializeVec10 (serializeVec10 v) = v`. -/
theorem deserializeVec10_serializeVec10 {ℓ : ℕ} (v : VecR (ZMod 1024) 256 ℓ) :
    deserializeVec10 (serializeVec10 v) = v := by
  funext i; unfold deserializeVec10
  rw [show (Vector.ofFn fun r : Fin 320 =>
      (serializeVec10 v).get ⟨i.val * 320 + r.val, vec10_idx_lt i r⟩) = serializeElem10 (v i) by
    apply byteArr_ext; intro r hr
    simp only [Vector.getElem_ofFn, serializeVec10, vector_get_eq,
      show (i.val * 320 + r) / 320 = i.val by omega, show (i.val * 320 + r) % 320 = r by omega],
    deserializeElem10_serializeElem10]

/-- Exact round-trip: `serializeVec10 (deserializeVec10 bs) = bs`. -/
theorem serializeVec10_deserializeVec10 {ℓ : ℕ} (bs : ByteArr (ℓ * 320)) :
    serializeVec10 (deserializeVec10 bs) = bs := by
  apply byteArr_ext; intro idx hidx
  simp only [serializeVec10, deserializeVec10, Vector.getElem_ofFn,
    serializeElem10_deserializeElem10, vector_get_eq]
  congr 1; omega

/-- `serializeVec10` is a bijection between `VecR (ZMod 1024) 256 ℓ` and `ByteArr (ℓ * 320)`. -/
theorem serializeVec10_bijective (ℓ : ℕ) : Function.Bijective (serializeVec10 (ℓ := ℓ)) :=
  bijective_of_inv _ _ deserializeVec10_serializeVec10 serializeVec10_deserializeVec10

/-- Serialize a Kopis-768 public key `(vecB, matSeed)` into `992` bytes. -/
def serializePk768 (pk : VecR (ZMod 1024) 256 3 × ByteArr 32) : ByteArr 992 :=
  concatBytes (serializeVec10 pk.1) pk.2
/-- Deserialize a `992`-byte Kopis-768 public key into `(vecB, matSeed)`. -/
def deserializePk768 (bs : ByteArr 992) : VecR (ZMod 1024) 256 3 × ByteArr 32 :=
  let p := splitBytes (m := 960) (k := 32) bs; (deserializeVec10 p.1, p.2)

/-- Exact round-trip: `deserializePk768 (serializePk768 pk) = pk`. -/
theorem deserializePk768_serializePk768 (pk : VecR (ZMod 1024) 256 3 × ByteArr 32) :
    deserializePk768 (serializePk768 pk) = pk := by
  simp [deserializePk768, serializePk768, splitBytes_concatBytes, deserializeVec10_serializeVec10]

/-- Exact round-trip: `serializePk768 (deserializePk768 bs) = bs`. -/
theorem serializePk768_deserializePk768 (bs : ByteArr 992) :
    serializePk768 (deserializePk768 bs) = bs := by
  simp [serializePk768, deserializePk768, serializeVec10_deserializeVec10,
    concatBytes_splitBytes (m := 960) (k := 32)]

/-- **Pass-2 Spec Finding #1 (Kopis-768):** every `992`-byte string is a valid public key. -/
theorem kopis768_every_992_byte_pk_valid :
    Function.Bijective serializePk768 ∧
      (∀ bs : ByteArr 992, serializePk768 (deserializePk768 bs) = bs) :=
  ⟨bijective_of_inv _ _ deserializePk768_serializePk768 serializePk768_deserializePk768,
   serializePk768_deserializePk768⟩

/-- Serialize a Kopis-1024 public key `(vecB, matSeed)` into `1312` bytes. -/
def serializePk1024 (pk : VecR (ZMod 1024) 256 4 × ByteArr 32) : ByteArr 1312 :=
  concatBytes (serializeVec10 pk.1) pk.2
/-- Deserialize a `1312`-byte Kopis-1024 public key into `(vecB, matSeed)`. -/
def deserializePk1024 (bs : ByteArr 1312) : VecR (ZMod 1024) 256 4 × ByteArr 32 :=
  let p := splitBytes (m := 1280) (k := 32) bs; (deserializeVec10 p.1, p.2)

/-- Exact round-trip: `deserializePk1024 (serializePk1024 pk) = pk`. -/
theorem deserializePk1024_serializePk1024 (pk : VecR (ZMod 1024) 256 4 × ByteArr 32) :
    deserializePk1024 (serializePk1024 pk) = pk := by
  simp [deserializePk1024, serializePk1024, splitBytes_concatBytes, deserializeVec10_serializeVec10]

/-- Exact round-trip: `serializePk1024 (deserializePk1024 bs) = bs`. -/
theorem serializePk1024_deserializePk1024 (bs : ByteArr 1312) :
    serializePk1024 (deserializePk1024 bs) = bs := by
  simp [serializePk1024, deserializePk1024, serializeVec10_deserializeVec10,
    concatBytes_splitBytes (m := 1280) (k := 32)]

/-- **Pass-2 Spec Finding #1 (Kopis-1024):** every `1312`-byte string is a valid public key. -/
theorem kopis1024_every_1312_byte_pk_valid :
    Function.Bijective serializePk1024 ∧
      (∀ bs : ByteArr 1312, serializePk1024 (deserializePk1024 bs) = bs) :=
  ⟨bijective_of_inv _ _ deserializePk1024_serializePk1024 serializePk1024_deserializePk1024,
   serializePk1024_deserializePk1024⟩

/-- Serialize a Kopis-768 ciphertext `(b', cm)` into `1088` bytes. -/
def serializeCt768 (ct : PkeCiphertext xiphos768Params) : ByteArr 1088 :=
  concatBytes (m := 3 * 320) (k := 128) (serializeVec10 (ℓ := 3) ct.vecBPrime) (serializeElem4 ct.cm)
/-- Deserialize a `1088`-byte Kopis-768 ciphertext. -/
def deserializeCt768 (bs : ByteArr 1088) : PkeCiphertext xiphos768Params :=
  let p := splitBytes (m := 3 * 320) (k := 128) bs
  { vecBPrime := deserializeVec10 (ℓ := 3) p.1, cm := deserializeElem4 p.2 }

/-- Exact round-trip: `deserializeCt768 (serializeCt768 ct) = ct`. -/
theorem deserializeCt768_serializeCt768 (ct : PkeCiphertext xiphos768Params) :
    deserializeCt768 (serializeCt768 ct) = ct := by
  cases ct; unfold deserializeCt768 serializeCt768; dsimp only
  rw [splitBytes_concatBytes (m := 3 * 320) (k := 128)]
  exact congrArg₂ PkeCiphertext.mk
    (deserializeVec10_serializeVec10 (ℓ := 3) _) (deserializeElem4_serializeElem4 _)

/-- Exact round-trip: `serializeCt768 (deserializeCt768 bs) = bs`. -/
theorem serializeCt768_deserializeCt768 (bs : ByteArr 1088) :
    serializeCt768 (deserializeCt768 bs) = bs := by
  simp [serializeCt768, deserializeCt768, serializeVec10_deserializeVec10,
    serializeElem4_deserializeElem4, concatBytes_splitBytes (m := 3 * 320) (k := 128)]

/-- `serializeCt768` is a bijection between `PkeCiphertext xiphos768Params` and `ByteArr 1088`. -/
theorem serializeCt768_bijective : Function.Bijective serializeCt768 :=
  bijective_of_inv _ _ deserializeCt768_serializeCt768 serializeCt768_deserializeCt768

/-- Serialize a Kopis-1024 ciphertext `(b', cm)` into `1472` bytes. -/
def serializeCt1024 (ct : PkeCiphertext xiphos1024Params) : ByteArr 1472 :=
  concatBytes (m := 4 * 320) (k := 192) (serializeVec10 (ℓ := 4) ct.vecBPrime) (serializeElem6 ct.cm)
/-- Deserialize a `1472`-byte Kopis-1024 ciphertext. -/
def deserializeCt1024 (bs : ByteArr 1472) : PkeCiphertext xiphos1024Params :=
  let p := splitBytes (m := 4 * 320) (k := 192) bs
  { vecBPrime := deserializeVec10 (ℓ := 4) p.1, cm := deserializeElem6 p.2 }

/-- Exact round-trip: `deserializeCt1024 (serializeCt1024 ct) = ct`. -/
theorem deserializeCt1024_serializeCt1024 (ct : PkeCiphertext xiphos1024Params) :
    deserializeCt1024 (serializeCt1024 ct) = ct := by
  cases ct; unfold deserializeCt1024 serializeCt1024; dsimp only
  rw [splitBytes_concatBytes (m := 4 * 320) (k := 192)]
  exact congrArg₂ PkeCiphertext.mk
    (deserializeVec10_serializeVec10 (ℓ := 4) _) (deserializeElem6_serializeElem6 _)

/-- Exact round-trip: `serializeCt1024 (deserializeCt1024 bs) = bs`. -/
theorem serializeCt1024_deserializeCt1024 (bs : ByteArr 1472) :
    serializeCt1024 (deserializeCt1024 bs) = bs := by
  simp [serializeCt1024, deserializeCt1024, serializeVec10_deserializeVec10,
    serializeElem6_deserializeElem6, concatBytes_splitBytes (m := 4 * 320) (k := 192)]

/-- `serializeCt1024` is a bijection between `PkeCiphertext xiphos1024Params` and `ByteArr 1472`. -/
theorem serializeCt1024_bijective : Function.Bijective serializeCt1024 :=
  bijective_of_inv _ _ deserializeCt1024_serializeCt1024 serializeCt1024_deserializeCt1024

end Xiphos.Kopis
