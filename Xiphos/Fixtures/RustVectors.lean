module

public import Xiphos.Params
public import Xiphos.Kopis.Ring
public import Xiphos.Kopis.PKE
public import Xiphos.Kopis.Serialize
public import Xiphos.Kopis.Bridge

@[expose] public section

/-!
# Bit-exact Rust differential test vectors for Kopis and Xiphos-768

Pins differential test vectors from `ref/xiphos-zcash-prototype` (commit
`e990d6431d3440000370705faacd64a818bf05f7`; `vectors/xiphos768.json` SHA-256
`a81e00db0d3b33c5ea32dbc3b1887545ec8dfc0a02e4e164609363363cae87b7`) and verifies exact agreement
in the Lean kernel across rounding, message decoding, 10/4/6/1-bit packing, negacyclic polynomial
multiplication, dense `(n = 4, ℓ = 2)` PKE, and a non-zero `(n = 256, ℓ = 3)` `Bridge` witness.

Externally cross-checked by `scripts/check_rust_vectors.py`.
-/

namespace Xiphos.Fixtures.RustVectors

open Xiphos Xiphos.Kopis Xiphos.Spec

/-! ## Provenance and `vectors/xiphos768.json` byte fixtures -/

/-- SHA-256 digest of `ref/xiphos-zcash-prototype/vectors/xiphos768.json`. -/
def xiphos768VectorsSha256 : String :=
  "a81e00db0d3b33c5ea32dbc3b1887545ec8dfc0a02e4e164609363363cae87b7"

/-- `keygen-0.sk` (32 bytes). -/
def keygen0SkBytes : List UInt8 :=
  [0xaf, 0x36, 0xd7, 0x1f, 0x41, 0xb1, 0xf1, 0x0f, 0x8b, 0x6c, 0x50, 0x54, 0xea, 0xd4, 0xe8, 0x02,
   0xfe, 0x5c, 0xdc, 0x7e, 0xac, 0x90, 0x88, 0x03, 0x4b, 0x8e, 0x35, 0x07, 0xb6, 0x90, 0x73, 0xca]

/-- `keygen-0.d` (11-byte Zcash diversifier). -/
def keygen0DivBytes : List UInt8 :=
  [0x0d, 0x59, 0x4e, 0x17, 0xf1, 0xda, 0xbb, 0x1e, 0x32, 0x52, 0x2f]

/-- `keygen-0.pk[960..992]` (32-byte diversified matrix seed `ρ_d`). -/
def keygen0MatSeedBytes : List UInt8 :=
  [0xd7, 0xd1, 0xbe, 0x0d, 0xe9, 0x99, 0xf7, 0xe5, 0xc4, 0x4a, 0x81, 0x5d, 0x65, 0xf3, 0x60, 0x22,
   0x2d, 0x39, 0x21, 0x5a, 0x61, 0x8c, 0x28, 0xf3, 0x70, 0x35, 0xfc, 0xa5, 0x6e, 0x04, 0x8e, 0x4a]

/-- `encap-0.randomness` (32-byte encapsulated message). -/
def encap0RandomnessBytes : List UInt8 :=
  [0x88, 0x83, 0xd3, 0xa5, 0xa2, 0xdf, 0x42, 0x5b, 0xd3, 0x07, 0xb9, 0x2b, 0xf1, 0x20, 0x16, 0x4b,
   0x87, 0x09, 0x13, 0x56, 0x5f, 0x7b, 0x5e, 0x67, 0xc8, 0x07, 0xb5, 0x6e, 0x42, 0x9d, 0x2f, 0xf4]

/-- Fixed-length `ByteArr 32` view of `keygen0SkBytes`. -/
def keygen0SkByteArr : ByteArr 32 := Vector.ofFn fun i => keygen0SkBytes.getD i.val 0
/-- Fixed-length `ByteArr 11` view of `keygen0DivBytes`. -/
def keygen0DivByteArr : ByteArr 11 := Vector.ofFn fun i => keygen0DivBytes.getD i.val 0
/-- Fixed-length `ByteArr 32` view of `keygen0MatSeedBytes`. -/
def keygen0MatSeedByteArr : ByteArr 32 := Vector.ofFn fun i => keygen0MatSeedBytes.getD i.val 0
/-- Fixed-length `ByteArr 32` view of `encap0RandomnessBytes`. -/
def encap0RandomnessByteArr : ByteArr 32 := Vector.ofFn fun i => encap0RandomnessBytes.getD i.val 0

/-- `Vector.get` agrees with `GetElem` indexing at `i.val`. -/
private theorem vector_get_eq {α : Type*} {n : ℕ} (v : Vector α n) (i : Fin n) :
    v.get i = v[i.val] := rfl

/-! ## `CompressToR10`, `CompressToRt`, and `DecodeMsg` vectors -/

/-- Pinned `(input mod 8192, expected mod 1024)` pairs for `CompressToR10`. -/
def compressToR10Vectors : List (Nat × Nat) :=
  [(0, 0), (1, 0), (3, 0), (4, 1), (5, 1), (7, 1), (8, 1), (11, 1), (12, 2),
   (1234, 154), (2718, 340), (3141, 393),
   (4091, 511), (4092, 512), (4095, 512), (4096, 512), (4099, 512), (4100, 513),
   (5678, 710), (6543, 818), (7777, 972),
   (8183, 1023), (8184, 1023), (8187, 1023), (8188, 0), (8189, 0), (8190, 0), (8191, 0)]

/-- **Rust match for `CompressToR10`.** Holds for both `xiphos768Params` and `xiphos1024Params`. -/
theorem compressToR10_matches_rust :
    (∀ p ∈ compressToR10Vectors,
      compressToRpCoeff xiphos768Params (p.1 : ZMod 8192) = (p.2 : ZMod 1024)) ∧
    (∀ p ∈ compressToR10Vectors,
      compressToRpCoeff xiphos1024Params (p.1 : ZMod 8192) = (p.2 : ZMod 1024)) :=
  ⟨fun p hp => ZMod.val_injective 1024 (by revert p hp; decide),
   fun p hp => ZMod.val_injective 1024 (by revert p hp; decide)⟩

/-- Pinned `(input mod 1024, expected mod 16)` pairs for Kopis-768 `CompressToRt` (`t = 4`). -/
def compressToRT768Vectors : List (Nat × Nat) :=
  [(0, 0), (3, 0), (4, 0), (59, 0), (60, 1), (63, 1), (64, 1), (123, 1), (124, 2), (137, 2),
   (255, 4), (256, 4), (419, 6), (507, 7), (508, 8), (512, 8), (683, 10), (767, 12), (768, 12),
   (888, 13), (955, 14), (956, 15), (1019, 15), (1020, 0), (1021, 0), (1023, 0)]

/-- **Rust match for Kopis-768 `CompressToRt` (`t = 4`).** -/
theorem compressToRT768_matches_rust :
    ∀ p ∈ compressToRT768Vectors,
      compressToRTCoeff xiphos768Params (p.1 : ZMod 1024) = (p.2 : ZMod 16) :=
  fun p hp => ZMod.val_injective 16 (by revert p hp; decide)

/-- Pinned `(input mod 1024, expected mod 64)` pairs for Kopis-1024 `CompressToRt` (`t = 6`). -/
def compressToRT1024Vectors : List (Nat × Nat) :=
  [(0, 0), (3, 0), (4, 0), (11, 0), (12, 1), (15, 1), (16, 1), (27, 1), (28, 2), (137, 8),
   (251, 15), (252, 16), (256, 16), (419, 26), (507, 31), (508, 32), (512, 32), (683, 42),
   (767, 48), (768, 48), (888, 55), (1003, 62), (1004, 63), (1019, 63),
   (1020, 0), (1021, 0), (1023, 0)]

/-- **Rust match for Kopis-1024 `CompressToRt` (`t = 6`).** -/
theorem compressToRT1024_matches_rust :
    ∀ p ∈ compressToRT1024Vectors,
      compressToRTCoeff xiphos1024Params (p.1 : ZMod 1024) = (p.2 : ZMod 64) :=
  fun p hp => ZMod.val_injective 64 (by revert p hp; decide)

/-- Pinned `(input mod 1024, expected bit)` pairs for Kopis-768 `DecodeMsg` (`h₂ = 228`). -/
def decodeMsg768Vectors : List (Nat × Nat) :=
  [(0, 0), (255, 0), (256, 0), (257, 0), (282, 0), (283, 0), (284, 1), (285, 1),
   (511, 1), (512, 1), (513, 1), (767, 1), (768, 1), (769, 1),
   (794, 1), (795, 1), (796, 0), (797, 0), (1023, 0)]

/-- **Rust match for Kopis-768 `DecodeMsg` (`h₂ = 228`).** -/
theorem decodeMsg768_matches_rust :
    ∀ p ∈ decodeMsg768Vectors,
      decodeMsgCoeff xiphos768Params (p.1 : ZMod 1024) = (p.2 : ZMod 2) := by decide

/-- Pinned `(input mod 1024, expected bit)` pairs for Kopis-1024 `DecodeMsg` (`h₂ = 252`). -/
def decodeMsg1024Vectors : List (Nat × Nat) :=
  [(0, 0), (255, 0), (256, 0), (257, 0), (258, 0), (259, 0), (260, 1), (261, 1),
   (511, 1), (512, 1), (513, 1), (767, 1), (768, 1), (769, 1),
   (770, 1), (771, 1), (772, 0), (773, 0), (1023, 0)]

/-- **Rust match for Kopis-1024 `DecodeMsg` (`h₂ = 252`).** -/
theorem decodeMsg1024_matches_rust :
    ∀ p ∈ decodeMsg1024Vectors,
      decodeMsgCoeff xiphos1024Params (p.1 : ZMod 1024) = (p.2 : ZMod 2) := by decide

/-! ## Bit-packing serialization vectors (10-bit, 4-bit, 6-bit, 1-bit) and wire slices -/

/-- Pinned 5-byte ↔ 4-coefficient 10-bit packing slices from `vectors/xiphos768.json`. -/
def pack10GroupVectors : List (String × List UInt8 × List Nat) :=
  [("keygen-0.pk[0..5]",    [0x27, 0x0c, 0xbd, 0x8b, 0x63], [39, 835, 187, 398]),
   ("keygen-0.pk[5..10]",   [0xf2, 0xd2, 0x33, 0x35, 0xf6], [754, 244, 851, 984]),
   ("keygen-0.pk[320..325]", [0xb3, 0xaa, 0xed, 0x3e, 0x4b], [691, 874, 1006, 300]),
   ("keygen-0.pk[640..645]", [0xa4, 0x89, 0xff, 0xa2, 0x1b], [420, 994, 559, 110]),
   ("keygen-0.pk[955..960]", [0xbe, 0xa4, 0x47, 0x7e, 0xa3], [190, 489, 996, 653]),
   ("encap-0.ct[0..5]",     [0x6e, 0x47, 0x7c, 0x33, 0x1a], [878, 785, 823, 104]),
   ("encap-0.ct[320..325]", [0xa8, 0xf5, 0x91, 0x2c, 0x7d], [424, 125, 713, 500]),
   ("encap-0.ct[640..645]", [0xc4, 0x35, 0x95, 0x9d, 0x3e], [452, 333, 473, 250]),
   ("encap-3.ct[0..5]",     [0x98, 0xec, 0x20, 0xd4, 0x41], [152, 59, 322, 263]),
   ("encap-3.pk[0..5]",     [0xff, 0xff, 0xff, 0xff, 0xff], [1023, 1023, 1023, 1023])]

/-- Checks `unpack10Group` and `pack10Group` against one `(5 bytes, 4 coeffs)` entry. -/
def checkPack10Entry (bs : List UInt8) (cs : List Nat) : Bool :=
  match bs, cs with
  | [b0, b1, b2, b3, b4], [c0, c1, c2, c3] =>
    let d : Fin 4 → ZMod 1024 := fun i => match i.val with | 0 => c0 | 1 => c1 | 2 => c2 | _ => c3
    let b : Fin 5 → UInt8 := fun j => match j.val with | 0 => b0 | 1 => b1 | 2 => b2 | 3 => b3 | _ => b4
    (List.finRange 4).all (fun i => decide (unpack10Group b0 b1 b2 b3 b4 i = d i)) &&
    (List.finRange 5).all (fun j => decide (pack10Group c0 c1 c2 c3 j = b j))
  | _, _ => false

/-- **Rust match for 10-bit block packing** across all 10 pinned 5-byte slices. -/
theorem pack10Group_vectors_match_rust :
    ∀ v ∈ pack10GroupVectors, checkPack10Entry v.2.1 v.2.2 = true := by decide

/-- First 10 bytes of `keygen-0.pk`. -/
def keygen0PkPrefix10Bytes : List UInt8 :=
  [0x27, 0x0c, 0xbd, 0x8b, 0x63, 0xf2, 0xd2, 0x33, 0x35, 0xf6]

/-- Eight `ZMod 1024` coefficients unpacked from `keygen0PkPrefix10Bytes`. -/
def keygen0PkPrefix8Coeffs : List Nat := [39, 835, 187, 398, 754, 244, 851, 984]

/-- `ByteArr 320` tiling `keygen0PkPrefix10Bytes`. -/
def elem10PeriodicBytes : ByteArr 320 :=
  Vector.ofFn fun idx => keygen0PkPrefix10Bytes.getD (idx.val % 10) 0

/-- `Poly (ZMod 1024) 256` tiling `keygen0PkPrefix8Coeffs`. -/
def elem10PeriodicPoly : Poly (ZMod 1024) 256 :=
  ⟨fun idx => (keygen0PkPrefix8Coeffs.getD (idx.val % 8) 0 : ZMod 1024)⟩

/-- **Full-polynomial 10-bit `serializeElem10` / `deserializeElem10` match.** -/
theorem elem10_full_periodic_matches_rust :
    deserializeElem10 elem10PeriodicBytes = elem10PeriodicPoly ∧
      serializeElem10 elem10PeriodicPoly = elem10PeriodicBytes := by
  have hdeser : deserializeElem10 elem10PeriodicBytes = elem10PeriodicPoly := by
    ext ⟨i, hi⟩
    simp only [deserializeElem10, elem10PeriodicBytes, elem10PeriodicPoly, Vector.getElem_ofFn]
    have hm : ∀ r < 5, (5 * (i / 4) + r) % 10 = (5 * ((i % 8) / 4) + r) % 10 := fun _ _ => by omega
    have hlt : i % 8 < 8 := Nat.mod_lt _ (by omega)
    rw [show 5 * (i / 4) % 10 = (5 * ((i % 8) / 4)) % 10 by omega,
        hm 1 (by omega), hm 2 (by omega), hm 3 (by omega), hm 4 (by omega),
        show (⟨i % 4, Nat.mod_lt i (by omega)⟩ : Fin 4) = ⟨(i % 8) % 4, by omega⟩ from
          Fin.ext (by change i % 4 = (i % 8) % 4; omega)]
    suffices ∀ j < 8,
        unpack10Group (keygen0PkPrefix10Bytes.getD (5 * (j / 4) % 10) 0)
          (keygen0PkPrefix10Bytes.getD ((5 * (j / 4) + 1) % 10) 0)
          (keygen0PkPrefix10Bytes.getD ((5 * (j / 4) + 2) % 10) 0)
          (keygen0PkPrefix10Bytes.getD ((5 * (j / 4) + 3) % 10) 0)
          (keygen0PkPrefix10Bytes.getD ((5 * (j / 4) + 4) % 10) 0) ⟨j % 4, by omega⟩ =
        (keygen0PkPrefix8Coeffs.getD j 0 : ZMod 1024) from this (i % 8) hlt
    intro j hj; interval_cases j <;> rfl
  exact ⟨hdeser, by rw [← hdeser, serializeElem10_deserializeElem10]⟩

/-- Full 992-byte all-`0xff` public key from `encap-3`. -/
def encap3PkBytes : ByteArr 992 := Vector.replicate 992 0xff

/-- Unpacked `(vecB, matSeed)` corresponding to `encap3PkBytes`. -/
def encap3PkUnpacked : VecR (ZMod 1024) 256 3 × ByteArr 32 :=
  (fun _ => ⟨fun _ => (1023 : ZMod 1024)⟩, Vector.replicate 32 0xff)

/-- **Full 992-byte `encap-3` public-key differential match.** -/
theorem encap3_pk_992_matches_rust :
    deserializePk768 encap3PkBytes = encap3PkUnpacked ∧
      serializePk768 encap3PkUnpacked = encap3PkBytes := by
  have hdeser : deserializePk768 encap3PkBytes = encap3PkUnpacked := by
    apply Prod.ext
    · funext ell; ext ⟨i, hi⟩
      simp only [deserializePk768, deserializePkGen, encap3PkBytes, encap3PkUnpacked, splitBytes, deserializeVec10,
        deserializeElem10, vector_get_eq, Vector.getElem_ofFn, Vector.getElem_replicate]
      have hlt : i % 4 < 4 := Nat.mod_lt _ (by omega)
      suffices ∀ j (hj : j < 4), unpack10Group 255 255 255 255 255 ⟨j, hj⟩ = 1023 from this (i % 4) hlt
      intro j hj; interval_cases j <;> rfl
    · exact byteArr_ext fun i hi => by
        simp [deserializePk768, deserializePkGen, encap3PkBytes, encap3PkUnpacked, splitBytes]
  exact ⟨hdeser, by rw [← hdeser, serializePk768_deserializePk768]⟩

/-- Spliced 992-byte `keygen-0.pk` carrying exact bytes at offsets `0..10`, `320..325`,
`640..645`, `955..960`, and `960..992`. -/
def keygen0PkSpliceBytes : ByteArr 992 :=
  Vector.ofFn fun idx : Fin 992 =>
    if idx.val < 10 then keygen0PkPrefix10Bytes.getD idx.val 0
    else if 320 ≤ idx.val ∧ idx.val < 325 then
      ([0xb3, 0xaa, 0xed, 0x3e, 0x4b] : List UInt8).getD (idx.val - 320) 0
    else if 640 ≤ idx.val ∧ idx.val < 645 then
      ([0xa4, 0x89, 0xff, 0xa2, 0x1b] : List UInt8).getD (idx.val - 640) 0
    else if 955 ≤ idx.val ∧ idx.val < 960 then
      ([0xbe, 0xa4, 0x47, 0x7e, 0xa3] : List UInt8).getD (idx.val - 955) 0
    else if 960 ≤ idx.val then keygen0MatSeedBytes.getD (idx.val - 960) 0
    else 0

/-- Direct coefficient extraction for `deserializePk768`. -/
private theorem deserializePk768_vecB_coeff (bs : ByteArr 992) (ell : Fin 3) (idx : Fin 256) :
    ((deserializePk768 bs).1 ell).coeff idx =
      let o := ell.val * 320 + 5 * (idx.val / 4)
      unpack10Group
        (bs[o]'(by omega)) (bs[o + 1]'(by omega)) (bs[o + 2]'(by omega))
        (bs[o + 3]'(by omega)) (bs[o + 4]'(by omega))
        ⟨idx.val % 4, Nat.mod_lt _ (by omega)⟩ := by
  simp only [deserializePk768, deserializePkGen, splitBytes, deserializeVec10, deserializeElem10,
    vector_get_eq, Vector.getElem_ofFn, Nat.add_assoc]

/-- **Full 992-byte `keygen-0` public-key wire-layout match.** -/
theorem keygen0_pk_splice_matches_rust :
    let pk := deserializePk768 keygen0PkSpliceBytes
    (pk.1 0).coeff ⟨0, by omega⟩ = 39 ∧ (pk.1 0).coeff ⟨1, by omega⟩ = 835 ∧
    (pk.1 0).coeff ⟨2, by omega⟩ = 187 ∧ (pk.1 0).coeff ⟨3, by omega⟩ = 398 ∧
    (pk.1 0).coeff ⟨4, by omega⟩ = 754 ∧ (pk.1 0).coeff ⟨5, by omega⟩ = 244 ∧
    (pk.1 0).coeff ⟨6, by omega⟩ = 851 ∧ (pk.1 0).coeff ⟨7, by omega⟩ = 984 ∧
    (pk.1 1).coeff ⟨0, by omega⟩ = 691 ∧ (pk.1 1).coeff ⟨1, by omega⟩ = 874 ∧
    (pk.1 1).coeff ⟨2, by omega⟩ = 1006 ∧ (pk.1 1).coeff ⟨3, by omega⟩ = 300 ∧
    (pk.1 2).coeff ⟨0, by omega⟩ = 420 ∧ (pk.1 2).coeff ⟨1, by omega⟩ = 994 ∧
    (pk.1 2).coeff ⟨2, by omega⟩ = 559 ∧ (pk.1 2).coeff ⟨3, by omega⟩ = 110 ∧
    (pk.1 2).coeff ⟨252, by omega⟩ = 190 ∧ (pk.1 2).coeff ⟨253, by omega⟩ = 489 ∧
    (pk.1 2).coeff ⟨254, by omega⟩ = 996 ∧ (pk.1 2).coeff ⟨255, by omega⟩ = 653 ∧
    pk.2 = keygen0MatSeedByteArr := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first
    | (rw [deserializePk768_vecB_coeff]; simp only [keygen0PkSpliceBytes, Vector.getElem_ofFn]; rfl)
    | exact byteArr_ext fun i hi => by
        simp [deserializePk768, deserializePkGen, splitBytes, keygen0PkSpliceBytes, keygen0MatSeedByteArr,
          show ¬(960 + i < 10) by omega, show ¬(320 ≤ 960 + i ∧ 960 + i < 325) by omega,
          show ¬(640 ≤ 960 + i ∧ 960 + i < 645) by omega]

/-- Pinned 8-byte ↔ 16-coefficient 4-bit packing slices from `encap-0.ct` and `encap-3.ct`. -/
def elem4SliceVectors : List (String × List UInt8 × List Nat) :=
  [("encap-0.ct[960..968]", [0x2a, 0xed, 0xd7, 0x52, 0xe5, 0x86, 0x8c, 0x23],
    [10, 2, 13, 14, 7, 13, 2, 5, 5, 14, 6, 8, 12, 8, 3, 2]),
   ("encap-0.ct[1080..1088]", [0xf6, 0x61, 0xba, 0xeb, 0xbf, 0xb2, 0x55, 0xb0],
    [6, 15, 1, 6, 10, 11, 11, 14, 15, 11, 2, 11, 5, 5, 0, 11]),
   ("encap-3.ct[960..968]", [0x88, 0x00, 0x00, 0x00, 0x80, 0x08, 0x08, 0x08],
    [8, 8, 0, 0, 0, 0, 0, 0, 0, 8, 8, 0, 8, 0, 8, 0]),
   ("encap-3.ct[1080..1088]", [0x7f, 0xf7, 0xff, 0x7f, 0xff, 0xf8, 0x7f, 0x77],
    [15, 7, 7, 15, 15, 15, 15, 7, 15, 15, 8, 15, 15, 7, 7, 7])]

/-- `ByteArr 128` tiling `encap-0.ct[960..968]`. -/
def encap0CmPeriodicBytes : ByteArr 128 :=
  Vector.ofFn fun idx =>
    ([0x2a, 0xed, 0xd7, 0x52, 0xe5, 0x86, 0x8c, 0x23] : List UInt8).getD (idx.val % 8) 0

/-- `Poly (ZMod 16) 256` tiling the 16 unpacked `encap-0` `cm` coefficients. -/
def encap0CmPeriodicPoly : Poly (ZMod 16) 256 :=
  ⟨fun idx =>
    (([10, 2, 13, 14, 7, 13, 2, 5, 5, 14, 6, 8, 12, 8, 3, 2] : List Nat).getD
      (idx.val % 16) 0 : ZMod 16)⟩

/-- **Full-polynomial 4-bit `serializeElem4` / `deserializeElem4` match on `encap-0` `cm`.** -/
theorem elem4_encap0_full_matches_rust :
    deserializeElem4 encap0CmPeriodicBytes = encap0CmPeriodicPoly ∧
      serializeElem4 encap0CmPeriodicPoly = encap0CmPeriodicBytes := by
  have hdeser : deserializeElem4 encap0CmPeriodicBytes = encap0CmPeriodicPoly := by
    ext ⟨i, hi⟩
    simp only [deserializeElem4, encap0CmPeriodicBytes, encap0CmPeriodicPoly, Vector.getElem_ofFn]
    have hlt : i % 16 < 16 := Nat.mod_lt _ (by omega)
    rw [show (i / 2) % 8 = (i % 16) / 2 by omega, show i % 2 = (i % 16) % 2 by omega]
    generalize hj : i % 16 = j at hlt ⊢; interval_cases j <;> rfl
  exact ⟨hdeser, by rw [← hdeser, serializeElem4_deserializeElem4]⟩

/-- Checks one 4-bit `(byte, low nibble, high nibble)` slice. -/
def checkElem4Slice (bs : List UInt8) (cs : List Nat) : Bool :=
  match bs, cs with
  | [], [] => true
  | b :: bs', c0 :: c1 :: cs' =>
    decide (((b.toNat % 16 : Nat) : ZMod 16) = (c0 : ZMod 16)) &&
    decide (((b.toNat / 16 : Nat) : ZMod 16) = (c1 : ZMod 16)) &&
    decide (UInt8.ofNat (c0 + c1 * 16) = b) && checkElem4Slice bs' cs'
  | _, _ => false

/-- **Rust match for all 4-bit `cm` slices.** -/
theorem elem4_slices_match_rust :
    ∀ v ∈ elem4SliceVectors, checkElem4Slice v.2.1 v.2.2 = true := by decide

/-- Spliced 1088-byte `encap-0.ct` carrying exact bytes at `0..5`, `320..325`, `640..645`,
`960..968`, and `1080..1088`. -/
def encap0CtSpliceBytes : ByteArr 1088 :=
  Vector.ofFn fun idx : Fin 1088 =>
    if idx.val < 5 then ([0x6e, 0x47, 0x7c, 0x33, 0x1a] : List UInt8).getD idx.val 0
    else if 320 ≤ idx.val ∧ idx.val < 325 then
      ([0xa8, 0xf5, 0x91, 0x2c, 0x7d] : List UInt8).getD (idx.val - 320) 0
    else if 640 ≤ idx.val ∧ idx.val < 645 then
      ([0xc4, 0x35, 0x95, 0x9d, 0x3e] : List UInt8).getD (idx.val - 640) 0
    else if 960 ≤ idx.val ∧ idx.val < 968 then
      ([0x2a, 0xed, 0xd7, 0x52, 0xe5, 0x86, 0x8c, 0x23] : List UInt8).getD (idx.val - 960) 0
    else if 1080 ≤ idx.val then
      ([0xf6, 0x61, 0xba, 0xeb, 0xbf, 0xb2, 0x55, 0xb0] : List UInt8).getD (idx.val - 1080) 0
    else 0

/-- Direct `vecBPrime` coefficient extraction for `deserializeCt768`. -/
private theorem deserializeCt768_vecBPrime_coeff (bs : ByteArr 1088) (ell : Fin 3) (idx : Fin 256) :
    ((deserializeCt768 bs).vecBPrime ell).coeff idx =
      let o := ell.val * 320 + 5 * (idx.val / 4)
      unpack10Group
        (bs[o]'(by omega)) (bs[o + 1]'(by omega)) (bs[o + 2]'(by omega))
        (bs[o + 3]'(by omega)) (bs[o + 4]'(by omega))
        ⟨idx.val % 4, Nat.mod_lt _ (by omega)⟩ := by
  simp only [deserializeCt768, splitBytes, deserializeVec10, deserializeElem10,
    vector_get_eq, Vector.getElem_ofFn, Nat.add_assoc]; rfl

/-- Direct `cm` coefficient extraction for `deserializeCt768`. -/
private theorem deserializeCt768_cm_coeff (bs : ByteArr 1088) (idx : Fin 256) :
    (deserializeCt768 bs).cm.coeff idx =
      let b := (bs[960 + idx.val / 2]'(by omega)).toNat
      if idx.val % 2 = 0 then ((b % 16 : ℕ) : ZMod 16) else ((b / 16 : ℕ) : ZMod 16) := by
  simp only [deserializeCt768, splitBytes, deserializeElem4, Vector.getElem_ofFn]; rfl

/-- **Full 1088-byte `encap-0` ciphertext wire-layout match.** -/
theorem encap0_ct_splice_matches_rust :
    let ct := deserializeCt768 encap0CtSpliceBytes
    (ct.vecBPrime (0 : Fin 3)).coeff (⟨0, by omega⟩ : Fin 256) = (878 : ZMod 1024) ∧
    (ct.vecBPrime (0 : Fin 3)).coeff (⟨1, by omega⟩ : Fin 256) = (785 : ZMod 1024) ∧
    (ct.vecBPrime (0 : Fin 3)).coeff (⟨2, by omega⟩ : Fin 256) = (823 : ZMod 1024) ∧
    (ct.vecBPrime (0 : Fin 3)).coeff (⟨3, by omega⟩ : Fin 256) = (104 : ZMod 1024) ∧
    (ct.vecBPrime (1 : Fin 3)).coeff (⟨0, by omega⟩ : Fin 256) = (424 : ZMod 1024) ∧
    (ct.vecBPrime (1 : Fin 3)).coeff (⟨1, by omega⟩ : Fin 256) = (125 : ZMod 1024) ∧
    (ct.vecBPrime (1 : Fin 3)).coeff (⟨2, by omega⟩ : Fin 256) = (713 : ZMod 1024) ∧
    (ct.vecBPrime (1 : Fin 3)).coeff (⟨3, by omega⟩ : Fin 256) = (500 : ZMod 1024) ∧
    (ct.vecBPrime (2 : Fin 3)).coeff (⟨0, by omega⟩ : Fin 256) = (452 : ZMod 1024) ∧
    (ct.vecBPrime (2 : Fin 3)).coeff (⟨1, by omega⟩ : Fin 256) = (333 : ZMod 1024) ∧
    (ct.vecBPrime (2 : Fin 3)).coeff (⟨2, by omega⟩ : Fin 256) = (473 : ZMod 1024) ∧
    (ct.vecBPrime (2 : Fin 3)).coeff (⟨3, by omega⟩ : Fin 256) = (250 : ZMod 1024) ∧
    ct.cm.coeff (⟨0, by omega⟩ : Fin 256) = (10 : ZMod 16) ∧
    ct.cm.coeff (⟨1, by omega⟩ : Fin 256) = (2 : ZMod 16) ∧
    ct.cm.coeff (⟨2, by omega⟩ : Fin 256) = (13 : ZMod 16) ∧
    ct.cm.coeff (⟨3, by omega⟩ : Fin 256) = (14 : ZMod 16) ∧
    ct.cm.coeff (⟨252, by omega⟩ : Fin 256) = (5 : ZMod 16) ∧
    ct.cm.coeff (⟨253, by omega⟩ : Fin 256) = (5 : ZMod 16) ∧
    ct.cm.coeff (⟨254, by omega⟩ : Fin 256) = (0 : ZMod 16) ∧
    ct.cm.coeff (⟨255, by omega⟩ : Fin 256) = (11 : ZMod 16) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first
    | (rw [deserializeCt768_vecBPrime_coeff]; simp only [encap0CtSpliceBytes, Vector.getElem_ofFn]; rfl)
    | (rw [deserializeCt768_cm_coeff]; simp only [encap0CtSpliceBytes, Vector.getElem_ofFn]; rfl)

/-- Pinned 3-byte ↔ 4-coefficient 6-bit packing vectors. -/
def pack6GroupVectors : List (String × List UInt8 × List Nat) :=
  [("zero",                 [0x00, 0x00, 0x00], [0, 0, 0, 0]),
   ("all-ff",               [0xff, 0xff, 0xff], [63, 63, 63, 63]),
   ("c0-mask",              [0x3f, 0x00, 0x00], [63, 0, 0, 0]),
   ("c1-mask",              [0xc0, 0x0f, 0x00], [0, 63, 0, 0]),
   ("c2-mask",              [0x00, 0xf0, 0x03], [0, 0, 63, 0]),
   ("c3-mask",              [0x00, 0x00, 0xfc], [0, 0, 0, 63]),
   ("encap-0.ct[960..963]", [0x2a, 0xed, 0xd7], [42, 52, 62, 53]),
   ("encap-0.ct[963..966]", [0x52, 0xe5, 0x86], [18, 21, 46, 33])]

/-- Checks `unpack6Group` and `pack6Group` against one `(3 bytes, 4 coeffs)` entry. -/
def checkPack6Entry (bs : List UInt8) (cs : List Nat) : Bool :=
  match bs, cs with
  | [b0, b1, b2], [c0, c1, c2, c3] =>
    let d : Fin 4 → ZMod 64 := fun i => match i.val with | 0 => c0 | 1 => c1 | 2 => c2 | _ => c3
    let b : Fin 3 → UInt8 := fun j => match j.val with | 0 => b0 | 1 => b1 | _ => b2
    (List.finRange 4).all (fun i => decide (unpack6Group b0 b1 b2 i = d i)) &&
    (List.finRange 3).all (fun j => decide (pack6Group c0 c1 c2 c3 j = b j))
  | _, _ => false

/-- **Rust match for 6-bit block packing.** -/
theorem pack6Group_vectors_match_rust :
    ∀ v ∈ pack6GroupVectors, checkPack6Entry v.2.1 v.2.2 = true := by decide

/-- `ByteArr 192` tiling `encap-0.ct[960..966]`. -/
def elem6PeriodicBytes : ByteArr 192 :=
  Vector.ofFn fun idx =>
    ([0x2a, 0xed, 0xd7, 0x52, 0xe5, 0x86] : List UInt8).getD (idx.val % 6) 0

/-- `Poly (ZMod 64) 256` tiling the 8 unpacked 6-bit coefficients. -/
def elem6PeriodicPoly : Poly (ZMod 64) 256 :=
  ⟨fun idx => (([42, 52, 62, 53, 18, 21, 46, 33] : List Nat).getD (idx.val % 8) 0 : ZMod 64)⟩

/-- **Full-polynomial 6-bit `serializeElem6` / `deserializeElem6` match.** -/
theorem elem6_full_periodic_matches_rust :
    deserializeElem6 elem6PeriodicBytes = elem6PeriodicPoly ∧
      serializeElem6 elem6PeriodicPoly = elem6PeriodicBytes := by
  have hdeser : deserializeElem6 elem6PeriodicBytes = elem6PeriodicPoly := by
    ext ⟨i, hi⟩
    simp only [deserializeElem6, elem6PeriodicBytes, elem6PeriodicPoly, Vector.getElem_ofFn]
    have hm : ∀ r < 3, (3 * (i / 4) + r) % 6 = (3 * ((i % 8) / 4) + r) % 6 := fun _ _ => by omega
    have hlt : i % 8 < 8 := Nat.mod_lt _ (by omega)
    rw [show 3 * (i / 4) % 6 = (3 * ((i % 8) / 4)) % 6 by omega,
        hm 1 (by omega), hm 2 (by omega),
        show (⟨i % 4, Nat.mod_lt i (by omega)⟩ : Fin 4) = ⟨(i % 8) % 4, by omega⟩ from
          Fin.ext (by change i % 4 = (i % 8) % 4; omega)]
    suffices ∀ j < 8,
        unpack6Group ([0x2a, 0xed, 0xd7, 0x52, 0xe5, 0x86].getD (3 * (j / 4) % 6) 0)
          ([0x2a, 0xed, 0xd7, 0x52, 0xe5, 0x86].getD ((3 * (j / 4) + 1) % 6) 0)
          ([0x2a, 0xed, 0xd7, 0x52, 0xe5, 0x86].getD ((3 * (j / 4) + 2) % 6) 0) ⟨j % 4, by omega⟩ =
        (([42, 52, 62, 53, 18, 21, 46, 33] : List Nat).getD j 0 : ZMod 64) from this (i % 8) hlt
    intro j hj; interval_cases j <;> rfl
  exact ⟨hdeser, by rw [← hdeser, serializeElem6_deserializeElem6]⟩

/-- First 32 unpacked LSB-first bits of `encap-0.randomness`. -/
def encap0RandFirst32Bits : List Nat :=
  [0, 0, 0, 1, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 1, 0, 1, 1, 1, 0, 1, 0, 0, 1, 0, 1]

/-- Last 16 unpacked LSB-first bits of `encap-0.randomness`. -/
def encap0RandLast16Bits : List Nat :=
  [1, 1, 1, 1, 0, 1, 0, 0, 0, 0, 1, 0, 1, 1, 1, 1]

/-- **Rust match for 1-bit message packing on `encap-0.randomness`.** -/
theorem elem1_encap0_randomness_matches_rust :
    let m := deserializeElem1 encap0RandomnessByteArr
    (∀ k : Fin 32, m.coeff ⟨k.val, by omega⟩ = (encap0RandFirst32Bits.getD k.val 0 : ZMod 2)) ∧
    (∀ k : Fin 16, m.coeff ⟨240 + k.val, by omega⟩ = (encap0RandLast16Bits.getD k.val 0 : ZMod 2)) ∧
    serializeElem1 m = encap0RandomnessByteArr :=
  ⟨by decide, by decide, serializeElem1_deserializeElem1 encap0RandomnessByteArr⟩

/-! ## Negacyclic polynomial multiplication in `R₁₃` and `R₁₀` -/

/-- Builds `Poly (ZMod m) n` from ascending natural-number coefficients. -/
def polyOfList {m n : ℕ} (cs : List Nat) : Poly (ZMod m) n :=
  ⟨fun i => (cs.getD i.val 0 : ZMod m)⟩

/-- Dense `n = 4` factor `a` in `R₁₃`. -/
def polyMulR13N4A : List Nat := [1234, 5678, 8191, 4096]
/-- Dense `n = 4` factor `b` in `R₁₃`. -/
def polyMulR13N4B : List Nat := [3, 8190, 4, 8189]
/-- Expected `a * b` in `R₁₃` (`n = 4`). -/
def polyMulR13N4Expected : List Nat := [4356, 6371, 5865, 6724]
/-- Dense `n = 4` factor `a` in `R₁₀`. -/
def polyMulR10N4A : List Nat := [300, 700, 1023, 512]
/-- Dense `n = 4` factor `b` in `R₁₀`. -/
def polyMulR10N4B : List Nat := [3, 1022, 4, 1021]
/-- Expected `a * b` in `R₁₀` (`n = 4`). -/
def polyMulR10N4Expected : List Nat := [956, 473, 309, 366]
/-- Dense `n = 8` factor `a` in `R₁₃`. -/
def polyMulR13N8A : List Nat := [100, 2000, 4095, 8191, 17, 6000, 3333, 7777]
/-- Dense `n = 8` factor `b` in `R₁₃`. -/
def polyMulR13N8B : List Nat := [1, 8191, 2, 8190, 3, 8189, 4, 8188]
/-- Expected `a * b` in `R₁₃` (`n = 8`). -/
def polyMulR13N8Expected : List Nat := [4777, 7831, 1202, 3400, 5739, 2099, 2394, 3530]
/-- Dense `n = 8` factor `a` in `R₁₀`. -/
def polyMulR10N8A : List Nat := [100, 200, 511, 1023, 17, 600, 333, 777]
/-- Dense `n = 8` factor `b` in `R₁₀`. -/
def polyMulR10N8B : List Nat := [1, 1023, 2, 1022, 3, 1021, 4, 1020]
/-- Expected `a * b` in `R₁₀` (`n = 8`). -/
def polyMulR10N8Expected : List Nat := [113, 535, 746, 120, 243, 131, 114, 474]

/-- **Rust match for dense `n = 4` negacyclic multiplication** in `R₁₃` and `R₁₀`. -/
theorem polyMul_n4_matches_rust :
    (∀ k : Fin 4, (polyOfList (m := 8192) (n := 4) polyMulR13N4A *
      polyOfList polyMulR13N4B).coeff k = (polyOfList polyMulR13N4Expected).coeff k) ∧
    (∀ k : Fin 4, (polyOfList (m := 1024) (n := 4) polyMulR10N4A *
      polyOfList polyMulR10N4B).coeff k = (polyOfList polyMulR10N4Expected).coeff k) := by decide

/-- **Rust match for dense `n = 8` negacyclic multiplication** in `R₁₃` and `R₁₀`. -/
theorem polyMul_n8_matches_rust :
    (∀ k : Fin 8, (polyOfList (m := 8192) (n := 8) polyMulR13N8A *
      polyOfList polyMulR13N8B).coeff k = (polyOfList polyMulR13N8Expected).coeff k) ∧
    (∀ k : Fin 8, (polyOfList (m := 1024) (n := 8) polyMulR10N8A *
      polyOfList polyMulR10N8B).coeff k = (polyOfList polyMulR10N8Expected).coeff k) := by decide

/-- Single monomial `c * X^d` in `Poly R n`. -/
def monomial {R : Type*} [Zero R] {n : ℕ} (c : R) (d : Fin n) : Poly R n :=
  ⟨fun i => if i = d then c else 0⟩

/-- Coefficient extraction for `monomial c d`. -/
@[simp] theorem monomial_coeff {R : Type*} [Zero R] {n : ℕ} (c : R) (d i : Fin n) :
    (monomial c d).coeff i = if i = d then c else 0 := rfl

/-- Single-index negacyclic product of `monomial a d₁` and `monomial b d₂`. -/
private theorem monomial_mul_coeff {R : Type*} [CommRing R] {n : ℕ}
    (a b : R) (d₁ d₂ k : Fin n) :
    (monomial a d₁ * monomial b d₂).coeff k =
      if h : d₁.val ≤ k.val then
        if (⟨k.val - d₁.val, by omega⟩ : Fin n) = d₂ then a * b else 0
      else
        if (⟨n + k.val - d₁.val, by omega⟩ : Fin n) = d₂ then -(a * b) else 0 := by
  rw [Poly.mul_coeff, Finset.sum_eq_single d₁]
  · simp only [monomial_coeff, ↓reduceIte]; split_ifs <;> simp
  · intro i _ hi; simp [monomial_coeff, hi]
  · intro h; exact absurd (Finset.mem_univ d₁) h

/-- Non-wrapping negacyclic monomial product (`d₁ + d₂ < n`). -/
theorem monomial_mul_lt {R : Type*} [CommRing R] {n : ℕ}
    (a b : R) (d₁ d₂ : Fin n) (hlt : d₁.val + d₂.val < n) :
    monomial a d₁ * monomial b d₂ = monomial (a * b) ⟨d₁.val + d₂.val, hlt⟩ := by
  ext k; rw [monomial_mul_coeff, monomial_coeff]
  by_cases h1 : d₁.val ≤ k.val
  · by_cases h2 : (⟨k.val - d₁.val, by omega⟩ : Fin n) = d₂
    · have hk : k = ⟨d₁.val + d₂.val, hlt⟩ := Fin.ext (by have := congrArg Fin.val h2; dsimp at *; omega)
      simp only [h1, h2, ↓reduceDIte, ↓reduceIte]; simp only [hk, ↓reduceIte]
    · have hk : k ≠ ⟨d₁.val + d₂.val, hlt⟩ := fun h => h2 (Fin.ext (by have := congrArg Fin.val h; dsimp at *; omega))
      simp only [h1, h2, hk, ↓reduceDIte, ↓reduceIte]
  · have hk : k ≠ ⟨d₁.val + d₂.val, hlt⟩ := fun h => by have := congrArg Fin.val h; dsimp at *; omega
    have h2 : (⟨n + k.val - d₁.val, by omega⟩ : Fin n) ≠ d₂ := fun h => by have := congrArg Fin.val h; dsimp at *; omega
    simp only [h1, h2, hk, ↓reduceDIte, ↓reduceIte]

/-- Wrapping negacyclic monomial product (`n ≤ d₁ + d₂`). -/
theorem monomial_mul_ge {R : Type*} [CommRing R] {n : ℕ}
    (a b : R) (d₁ d₂ : Fin n) (hge : n ≤ d₁.val + d₂.val) :
    monomial a d₁ * monomial b d₂ =
      monomial (-(a * b)) ⟨d₁.val + d₂.val - n, by have := d₁.isLt; have := d₂.isLt; omega⟩ := by
  have := d₁.isLt; have := d₂.isLt
  ext k; have := k.isLt; rw [monomial_mul_coeff, monomial_coeff]
  by_cases h1 : d₁.val ≤ k.val
  · have hk : k ≠ ⟨d₁.val + d₂.val - n, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at *; omega
    have h2 : (⟨k.val - d₁.val, by omega⟩ : Fin n) ≠ d₂ := fun h => by have := congrArg Fin.val h; dsimp at *; omega
    simp only [h1, h2, hk, ↓reduceDIte, ↓reduceIte]
  · by_cases h2 : (⟨n + k.val - d₁.val, by omega⟩ : Fin n) = d₂
    · have hk : k = ⟨d₁.val + d₂.val - n, by omega⟩ := Fin.ext (by have := congrArg Fin.val h2; dsimp at *; omega)
      simp only [h1, h2, ↓reduceDIte, ↓reduceIte]; simp only [hk, ↓reduceIte]
    · have hk : k ≠ ⟨d₁.val + d₂.val - n, by omega⟩ := fun h => h2 (Fin.ext (by have := congrArg Fin.val h; dsimp at *; omega))
      simp only [h1, h2, hk, ↓reduceDIte, ↓reduceIte]

/-- **Negacyclic wrap-around at `n = 256`:** `X^200 * X^100 = -X^44` in `R₁₃` and `R₁₀`. -/
theorem polyMul_n256_wrap_monomial_matches_rust :
    (monomial (n := 256) (1 : ZMod 8192) ⟨200, by omega⟩ *
        monomial (n := 256) (1 : ZMod 8192) ⟨100, by omega⟩ =
      monomial (n := 256) (8191 : ZMod 8192) ⟨44, by omega⟩) ∧
    (monomial (n := 256) (1 : ZMod 1024) ⟨200, by omega⟩ *
        monomial (n := 256) (1 : ZMod 1024) ⟨100, by omega⟩ =
      monomial (n := 256) (1023 : ZMod 1024) ⟨44, by omega⟩) :=
  ⟨by rw [monomial_mul_ge _ _ _ _ (by decide), show -((1 : ZMod 8192) * 1) = 8191 by decide]; rfl,
   by rw [monomial_mul_ge _ _ _ _ (by decide), show -((1 : ZMod 1024) * 1) = 1023 by decide]; rfl⟩

/-- **Sparse `n = 256` multi-term negacyclic product in `R₁₃` and `R₁₀`.** -/
theorem polyMul_n256_sparse_matches_rust :
    ((monomial (n := 256) (3 : ZMod 8192) ⟨200, by omega⟩ +
        monomial (n := 256) (5 : ZMod 8192) ⟨10, by omega⟩) *
      (monomial (n := 256) (7 : ZMod 8192) ⟨100, by omega⟩ +
        monomial (n := 256) (11 : ZMod 8192) ⟨250, by omega⟩) =
      monomial (n := 256) (8171 : ZMod 8192) ⟨44, by omega⟩ +
      monomial (n := 256) (8159 : ZMod 8192) ⟨194, by omega⟩ +
      monomial (n := 256) (35 : ZMod 8192) ⟨110, by omega⟩ +
      monomial (n := 256) (8137 : ZMod 8192) ⟨4, by omega⟩) ∧
    ((monomial (n := 256) (3 : ZMod 1024) ⟨200, by omega⟩ +
        monomial (n := 256) (5 : ZMod 1024) ⟨10, by omega⟩) *
      (monomial (n := 256) (7 : ZMod 1024) ⟨100, by omega⟩ +
        monomial (n := 256) (11 : ZMod 1024) ⟨250, by omega⟩) =
      monomial (n := 256) (1003 : ZMod 1024) ⟨44, by omega⟩ +
      monomial (n := 256) (991 : ZMod 1024) ⟨194, by omega⟩ +
      monomial (n := 256) (35 : ZMod 1024) ⟨110, by omega⟩ +
      monomial (n := 256) (969 : ZMod 1024) ⟨4, by omega⟩) :=
  ⟨by rw [add_mul, mul_add, mul_add, monomial_mul_ge _ _ _ _ (by decide),
        monomial_mul_ge _ _ _ _ (by decide), monomial_mul_lt _ _ _ _ (by decide),
        monomial_mul_ge _ _ _ _ (by decide), show -((3 : ZMod 8192) * 7) = 8171 by decide,
        show -((3 : ZMod 8192) * 11) = 8159 by decide, show (5 : ZMod 8192) * 7 = 35 by decide,
        show -((5 : ZMod 8192) * 11) = 8137 by decide, ← add_assoc]; rfl,
   by rw [add_mul, mul_add, mul_add, monomial_mul_ge _ _ _ _ (by decide),
        monomial_mul_ge _ _ _ _ (by decide), monomial_mul_lt _ _ _ _ (by decide),
        monomial_mul_ge _ _ _ _ (by decide), show -((3 : ZMod 1024) * 7) = 1003 by decide,
        show -((3 : ZMod 1024) * 11) = 991 by decide, show (5 : ZMod 1024) * 7 = 35 by decide,
        show -((5 : ZMod 1024) * 11) = 969 by decide, ← add_assoc]; rfl⟩

/-! ## Concrete dense Kopis-768-modulus PKE vector (`n = 4, ℓ = 2`) -/

/-- Small-degree (`n = 4, ℓ = 2`) params with Kopis-768 moduli (`q = 8192, p = 1024, T = 16`). -/
def toyKopis768Params : XiphosParams :=
  { n := 4, ℓ := 2, logQ := 13, logP := 10, logT := 4, μ := 8
    divLen := 11, skSize := 32, pkSize := 42, ctSize := 12
    hn := by omega, hℓ := by omega, hlogT_pos := by omega
    hlogT_lt_logP := by omega, hlogP_lt_logQ := by omega, hμ_pos := by omega
    hμ_even := ⟨4, rfl⟩, hdiv8_pk := ⟨10, rfl⟩, hdiv8_ct := ⟨2, rfl⟩
    hpkSize := rfl, hctSize := rfl }

/-- Concrete `2 × 2` matrix `A` entries over `R₁₃` (`n = 4`). -/
def toyMatAEntries : List (List (List Nat)) :=
  [[[1234, 5678, 8191, 4096], [2718, 3141, 1618, 6543]],
   [[7777, 1111, 4444, 2222], [5000, 3000, 7000, 1000]]]
/-- Concrete CBD_8-range secret vector `s`. -/
def toySecSEntries : List (List Nat) := [[1, 8190, 3, 8191], [8189, 2, 0, 4]]
/-- Concrete CBD_8-range ephemeral secret `s'`. -/
def toySecSPrimeEntries : List (List Nat) := [[2, 8191, 8190, 1], [3, 0, 8188, 2]]
/-- Concrete message polynomial `m = 1 + X^2 + X^3`. -/
def toyMsgEntries : List Nat := [1, 0, 1, 1]
/-- Expected `pk.vecB`. -/
def toyExpectedVecBEntries : List (List Nat) := [[933, 219, 127, 510], [184, 231, 927, 7]]
/-- Expected `ct.vecBPrime`. -/
def toyExpectedVecBPrimeEntries : List (List Nat) := [[130, 190, 178, 298], [651, 205, 673, 819]]
/-- Expected `ct.cm`. -/
def toyExpectedCmEntries : List Nat := [9, 4, 3, 5]

/-- Concrete matrix `A` for `toyKopis768Params`. -/
def toyMatA : MatR (ZMod toyKopis768Params.q) toyKopis768Params.n toyKopis768Params.ℓ :=
  fun i j => polyOfList ((toyMatAEntries.getD i.val []).getD j.val [])
/-- Concrete secret vector `s` for `toyKopis768Params`. -/
def toySecS : VecR (ZMod toyKopis768Params.q) toyKopis768Params.n toyKopis768Params.ℓ :=
  fun i => polyOfList (toySecSEntries.getD i.val [])
/-- Concrete ephemeral secret `s'` for `toyKopis768Params`. -/
def toySecSPrime : VecR (ZMod toyKopis768Params.q) toyKopis768Params.n toyKopis768Params.ℓ :=
  fun i => polyOfList (toySecSPrimeEntries.getD i.val [])
/-- Concrete message polynomial `m` for `toyKopis768Params`. -/
def toyMsg : Poly2 toyKopis768Params := polyOfList toyMsgEntries

/-- **Concrete dense Kopis-768-modulus PKE differential match and round-trip.** -/
theorem toyKopis768_pke_matches_rust :
    let pk := pkeKeyGenFromSamples toyKopis768Params toyMatA toySecS
    let ct := pkeEncryptFromNonce toyKopis768Params pk toyMsg toySecSPrime
    (∀ (i : Fin 2) (k : Fin 4),
      (pk.vecB i).coeff k = ((toyExpectedVecBEntries.getD i.val []).getD k.val 0 : ZMod 1024)) ∧
    (∀ (i : Fin 2) (k : Fin 4),
      (ct.vecBPrime i).coeff k =
        ((toyExpectedVecBPrimeEntries.getD i.val []).getD k.val 0 : ZMod 1024)) ∧
    (∀ k : Fin 4,
      ct.cm.coeff k = (toyExpectedCmEntries.getD k.val 0 : ZMod 16)) ∧
    (∀ k : Fin 4, (pkeDecrypt toyKopis768Params toySecS ct).coeff k = toyMsg.coeff k) :=
  ⟨fun i k => ZMod.val_injective 1024 (by revert i k; decide),
   fun i k => ZMod.val_injective 1024 (by revert i k; decide),
   fun k => ZMod.val_injective 16 (by revert k; decide),
   fun k => ZMod.val_injective 2 (by revert k; decide)⟩

/-! ## Concrete non-zero `xiphos768Params` PKE and `Bridge` non-vacuity witness -/

/-- Bounds every coefficient of `e * monomial c d` when `|e_j| ≤ B` and `|c| ≤ C`. -/
private theorem abs_mul_monomial_le {n : ℕ} (e : PolyZ n) (c : ℤ) (d : Fin n)
    (B C : ℤ) (he : ∀ j : Fin n, |e.coeff j| ≤ B) (hc : |c| ≤ C) (k : Fin n) :
    |(e * monomial c d).coeff k| ≤ B * C := by
  rw [Poly.mul_comm, Poly.mul_coeff, Finset.sum_eq_single d]
  · simp only [monomial_coeff, ↓reduceIte]
    split_ifs <;> simp only [abs_neg, abs_mul] <;>
      exact (mul_le_mul hc (he _) (abs_nonneg _) (le_trans (abs_nonneg c) hc)).trans_eq (mul_comm _ _)
  · intro i _ hi; simp [monomial_coeff, hi]
  · intro h; exact absurd (Finset.mem_univ d) h

/-- Generic bound `|vecDot e (vecMap centeredVal v)| ≤ 36` for a 3-entry monomial vector `v`
whose centered non-zero coefficients have magnitude `≤ 3`, given `|e| ≤ 4`. -/
private theorem abs_vecDot_monomial3_le (e : VecR ℤ 256 3) (v : VecR (ZMod 8192) 256 3)
    (c0 c1 c2 : ZMod 8192) (d0 d1 d2 : Fin 256)
    (hv0 : v 0 = monomial c0 d0) (hv1 : v 1 = monomial c1 d1) (hv2 : v 2 = monomial c2 d2)
    (hc0 : |centeredVal c0| ≤ 3) (hc1 : |centeredVal c1| ≤ 3) (hc2 : |centeredVal c2| ≤ 3)
    (he : ∀ (i : Fin 3) (j : Fin 256), |(e i).coeff j| ≤ 4) (k : Fin 256) :
    |(vecDot e (vecMap centeredVal v)).coeff k| ≤ 36 := by
  have h0 : centeredVal (0 : ZMod 8192) = 0 := by decide
  have map_m : ∀ (c : ZMod 8192) (d : Fin 256),
      (monomial c d).map centeredVal = monomial (centeredVal c) d := fun c d => by
    ext i; simp only [Poly.map_coeff, monomial_coeff]; split_ifs <;> simp [h0]
  unfold vecDot; rw [Poly.sum_coeff, Fin.sum_univ_three]
  have hterm : ∀ (i : Fin 3) (c : ZMod 8192) (d : Fin 256),
      v i = monomial c d → |centeredVal c| ≤ 3 → |(e i * vecMap centeredVal v i).coeff k| ≤ 12 :=
    fun i c d hvi hci => by
      change |(e i * (v i).map centeredVal).coeff k| ≤ 12
      rw [hvi, map_m]; exact abs_mul_monomial_le (e i) _ _ 4 3 (he i) hci k
  have t0 := hterm 0 c0 d0 hv0 hc0
  have t1 := hterm 1 c1 d1 hv1 hc1
  have t2 := hterm 2 c2 d2 hv2 hc2
  have := abs_add_le ((e 0 * vecMap centeredVal v 0).coeff k + (e 1 * vecMap centeredVal v 1).coeff k)
    ((e 2 * vecMap centeredVal v 2).coeff k)
  have := abs_add_le ((e 0 * vecMap centeredVal v 0).coeff k) ((e 1 * vecMap centeredVal v 1).coeff k)
  omega

/-- Concrete non-zero diagonal monomial matrix `A` for `xiphos768Params` (`n = 256, ℓ = 3`). -/
def nzMatA : MatR (ZMod 8192) 256 3 := fun i j => match i.val, j.val with
  | 0, 0 => monomial 137 ⟨10, by omega⟩ | 1, 1 => monomial 251 ⟨20, by omega⟩
  | 2, 2 => monomial 509 ⟨30, by omega⟩ | _, _ => 0

/-- Concrete non-zero CBD_8-range secret vector `s` (`2 X^5, -X^12, 3 X^250`). -/
def nzSecS : VecR (ZMod 8192) 256 3 := fun i => match i.val with
  | 0 => monomial 2 ⟨5, by omega⟩ | 1 => monomial 8191 ⟨12, by omega⟩ | _ => monomial 3 ⟨250, by omega⟩

/-- Concrete non-zero CBD_8-range ephemeral secret `s'` (`3 X^253, 2 X^100, -2 X^40`). -/
def nzSecSPrime : VecR (ZMod 8192) 256 3 := fun i => match i.val with
  | 0 => monomial 3 ⟨253, by omega⟩ | 1 => monomial 2 ⟨100, by omega⟩ | _ => monomial 8190 ⟨40, by omega⟩

/-- Witness inputs `nzMatA`, `nzSecS`, `nzSecSPrime`, and `encap0RandomnessByteArr` are non-zero. -/
theorem nz_witness_inputs_nonzero :
    nzMatA ≠ (fun _ _ => 0) ∧ nzSecS ≠ (fun _ => 0) ∧ nzSecSPrime ≠ (fun _ => 0) ∧
    deserializeElem1 encap0RandomnessByteArr ≠ 0 :=
  ⟨fun h => by have := congrArg (fun M => (M 0 0).coeff ⟨10, by omega⟩) h; revert this; decide,
   fun h => by have := congrArg (fun v => (v 0).coeff ⟨5, by omega⟩) h; revert this; decide,
   fun h => by have := congrArg (fun v => (v 0).coeff ⟨253, by omega⟩) h; revert this; decide,
   fun h => by have := congrArg (fun f => f.coeff ⟨3, by omega⟩) h; revert this; decide⟩

/-- Every coefficient of `pkeNoiseP` for `nzMatA`, `nzSecS`, `nzSecSPrime` lies in `[-256, 256)`. -/
theorem nz_pkeNoiseP_bounds (m : Poly2 xiphos768Params) (k : Fin 256) :
    -(256 : ℤ) ≤ (pkeNoiseP xiphos768Params nzMatA nzSecS nzSecSPrime m).coeff k ∧
      (pkeNoiseP xiphos768Params nzMatA nzSecS nzSecSPrime m).coeff k < (256 : ℤ) := by
  have h1 := abs_vecDot_monomial3_le
    (compressToR10ErrVec xiphos768Params (matVecMul nzMatA nzSecSPrime))
    nzSecS 2 8191 3 ⟨5, by omega⟩ ⟨12, by omega⟩ ⟨250, by omega⟩ rfl rfl rfl
    (by decide) (by decide) (by decide) (fun _ _ => abs_compressToRpErr_le xiphos768Params _) k
  have h2 := abs_vecDot_monomial3_le
    (compressToR10ErrVec xiphos768Params (matVecMul (matTranspose nzMatA) nzSecS))
    nzSecSPrime 3 2 8190 ⟨253, by omega⟩ ⟨100, by omega⟩ ⟨40, by omega⟩ rfl rfl rfl
    (by decide) (by decide) (by decide) (fun _ _ => abs_compressToRpErr_le xiphos768Params _) k
  have hct : |(pkeCiphertextNoiseP xiphos768Params nzMatA nzSecS nzSecSPrime m).coeff k| ≤ 32 :=
    abs_compressToRTErr_le xiphos768Params _
  have hd : -(72 : ℤ) ≤ (pkeInnerNoiseQ xiphos768Params nzMatA nzSecS nzSecSPrime).coeff k ∧
      (pkeInnerNoiseQ xiphos768Params nzMatA nzSecS nzSecSPrime).coeff k ≤ 72 := by
    have htri := (abs_sub _ _).trans (add_le_add h1 h2)
    have heq : (pkeInnerNoiseQ xiphos768Params nzMatA nzSecS nzSecSPrime).coeff k =
        (vecDot (compressToR10ErrVec xiphos768Params (matVecMul nzMatA nzSecSPrime))
          (vecMap centeredVal nzSecS)).coeff k -
        (vecDot (compressToR10ErrVec xiphos768Params (matVecMul (matTranspose nzMatA) nzSecS))
          (vecMap centeredVal nzSecSPrime)).coeff k := rfl
    have habs : |(pkeInnerNoiseQ xiphos768Params nzMatA nzSecS nzSecSPrime).coeff k| ≤ 72 := by
      rw [heq]; exact htri.trans (by norm_num)
    exact abs_le.mp habs
  have ⟨hcl, hcu⟩ := abs_le.mp hct
  unfold pkeNoiseP; dsimp only
  rw [show ((2 ^ xiphos768Params.shiftQP : ℕ) : ℤ) = 8 from rfl]
  omega

/-- **Concrete non-zero Xiphos-768 PKE round-trip witness.** -/
theorem xiphos768_nonzero_pke_roundtrip :
    let m := deserializeElem1 encap0RandomnessByteArr
    pkeDecrypt xiphos768Params nzSecS
      (pkeEncryptFromNonce xiphos768Params
        (pkeKeyGenFromSamples xiphos768Params nzMatA nzSecS) m nzSecSPrime) = m :=
  pkeDecrypt_pkeEncrypt_eq_of_noiseP_bounds xiphos768Params nzMatA nzSecS nzSecSPrime
    (deserializeElem1 encap0RandomnessByteArr)
    (nz_pkeNoiseP_bounds (deserializeElem1 encap0RandomnessByteArr))

/-- **Concrete non-zero `KopisHashOracles` bundle** for the end-to-end bridge witness. -/
def nzBridgeOracles : KopisHashOracles xiphos768Params :=
  { H_kg sk := (keygen0MatSeedByteArr, sk, encap0RandomnessByteArr)
    H_div rho _ := rho, H_pk _ := keygen0MatSeedByteArr
    H_fo m _ := { kopisSharedSecret := m, pkeRand := encap0RandomnessByteArr }
    H_ct _ := encap0RandomnessByteArr, H_ss m _ := m, H_fb z _ := z
    samplers := { genMat := fun _ => nzMatA
                  genSecret := fun seed => if seed = keygen0SkByteArr then nzSecS else nzSecSPrime } }

/-- **Concrete non-zero `Xiphos.Kopis.Bridge` non-vacuity witness.** -/
theorem xiphos768_nonzero_bridge_nonvacuity :
    let P := kopis768XiphosPrimitives nzBridgeOracles
    let pkD := XiphosSkToPk P keygen0SkByteArr keygen0DivByteArr
    let enc := XiphosEncap P encap0RandomnessByteArr pkD
    let expectedK : Bytes 32 := enc.sharedSecret
    let decrypt : Bytes 32 → ClosureResult (Bytes 11) Nat :=
      fun k => if k = expectedK then .ok keygen0DivByteArr 100000 else .err
    XiphosDecap P keygen0SkByteArr enc.ct decrypt = some 100000 := by
  dsimp only
  apply kopis768_xiphosDecap_xiphosEncap_eq nzBridgeOracles keygen0SkByteArr keygen0DivByteArr
    encap0RandomnessByteArr 100000
  · dsimp only; intro k
    have hne : encap0RandomnessByteArr ≠ keygen0SkByteArr :=
      fun h => by have := congrArg (fun v : ByteArr 32 => v[0]) h; revert this; decide
    simpa only [kopis768XiphosPrimitives, kopisXiphosPrimitives, kopisParamPrimitives,
      ParamPrimitives.toPrimitives, XiphosExpandSecretKey, nzBridgeOracles, hne, ↓reduceIte]
      using nz_pkeNoiseP_bounds (deserializeElem1 encap0RandomnessByteArr) k
  · exact ite_eq_left_of_eq_true _ _ (eq_true rfl)

end Xiphos.Fixtures.RustVectors
