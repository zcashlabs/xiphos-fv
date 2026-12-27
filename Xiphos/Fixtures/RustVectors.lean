module

public import Xiphos.Params
public import Xiphos.Kopis.Ring
public import Xiphos.Kopis.PKE
public import Xiphos.Kopis.Serialize
public import Xiphos.Kopis.Bridge

@[expose] public section

/-!
# Bit-exact Rust differential test vectors for Kopis and Xiphos-768

This module pins concrete differential test vectors extracted from the Rust reference prototype
(`ref/xiphos-zcash-prototype`, commit `e990d6431d3440000370705faacd64a818bf05f7`; spec
`zcash/zips` PR #1499 commit `b31d2534e9d2c3deb490affe4e124398962ae8bf`;
`vectors/xiphos768.json` SHA-256
`a81e00db0d3b33c5ea32dbc3b1887545ec8dfc0a02e4e164609363363cae87b7`) and proves exact agreement
with the Lean formalization across arithmetic, compression, decoding, bit-packing serialization,
and Kopis PKE encryption/decryption.

## What is here

* **Provenance constants**: `xiphos768VectorsSha256` and real byte slices from `keygen-0`,
  `encap-0`, and `encap-3` of `vectors/xiphos768.json`.
* **Rounding and message decoding** (`vendor/kopis/src/pke.rs`):
  * `compressToR10_matches_rust` (`CompressToR10` on boundary and interior `ZMod 8192` inputs for
    both Kopis-768 and Kopis-1024);
  * `compressToRT768_matches_rust` and `compressToRT1024_matches_rust` (`CompressToRt` for `t = 4`
    and `t = 6`);
  * `decodeMsg768_matches_rust` and `decodeMsg1024_matches_rust` (`DecodeMsg` across quarter-modulus
    and `h₂` flip thresholds for `h₂ = 228` and `h₂ = 252`).
* **Bit-packing codecs** (`vendor/kopis/src/ser.rs`):
  * 10-bit `pack10Group`/`unpack10Group`, full `ByteArr 320` `serializeElem10`/`deserializeElem10`,
    full `ByteArr 992` `serializePk768`/`deserializePk768` on `encap-3` (all-`0xff`) and a
    `keygen-0` spliced public key;
  * 4-bit `serializeElem4`/`deserializeElem4` and `ByteArr 1088` `serializeCt768`/`deserializeCt768`
    on `encap-0` and `encap-3` ciphertext slices;
  * 6-bit `pack6Group`/`unpack6Group` and full `ByteArr 192` `serializeElem6`/`deserializeElem6`;
  * 1-bit `pack1Byte`/`unpack1Bit` and full `ByteArr 32` `serializeElem1`/`deserializeElem1` on
    `encap-0.randomness`.
* **Negacyclic polynomial multiplication** (`vendor/kopis/src/arithmetic/ntt_arith.rs`):
  * Dense `n = 4` and `n = 8` products in `R₁₃` (`ZMod 8192`) and `R₁₀` (`ZMod 1024`);
  * Exact sparse `n = 256` wrap-around products (`X^200 * X^100 = -X^44` and a four-term product)
    in both `Poly (ZMod 8192) 256` and `Poly (ZMod 1024) 256`.
* **End-to-end Kopis PKE and serialized bridge witnesses**:
  * `toyKopis768_pke_matches_rust`: concrete dense `(n = 4, ℓ = 2)` Kopis-768-modulus
    (`q = 8192, p = 1024, T = 16`) key generation, encryption, and decryption matching Rust;
  * `xiphos768_nonzero_pke_roundtrip` and `xiphos768_nonzero_bridge_nonvacuity`: concrete non-zero
    `(n = 256, ℓ = 3)` PKE and `kopis768XiphosPrimitives` KEM round-trip witness using `keygen-0`
    and `encap-0` byte inputs.

## External cross-check

`scripts/check_rust_vectors.py` parses every pinned table and byte slice in this file and verifies
them against `ref/xiphos-zcash-prototype/vectors/xiphos768.json` (when present) and an independent
Python implementation of the Rust formulas in `vendor/kopis/src/{ser,pke,arithmetic/ntt_arith}.rs`.
-/

namespace Xiphos.Fixtures.RustVectors

open Xiphos
open Xiphos.Kopis
open Xiphos.Spec

/-! ## Provenance and real `vectors/xiphos768.json` byte fixtures -/

/-- SHA-256 hex digest of `ref/xiphos-zcash-prototype/vectors/xiphos768.json`
(prototype commit `e990d6431d3440000370705faacd64a818bf05f7`). -/
def xiphos768VectorsSha256 : String :=
  "a81e00db0d3b33c5ea32dbc3b1887545ec8dfc0a02e4e164609363363cae87b7"

/-- `keygen-0.sk` (32 bytes) from `vectors/xiphos768.json`. -/
def keygen0SkBytes : List UInt8 :=
  [0xaf, 0x36, 0xd7, 0x1f, 0x41, 0xb1, 0xf1, 0x0f, 0x8b, 0x6c, 0x50, 0x54, 0xea, 0xd4, 0xe8, 0x02,
   0xfe, 0x5c, 0xdc, 0x7e, 0xac, 0x90, 0x88, 0x03, 0x4b, 0x8e, 0x35, 0x07, 0xb6, 0x90, 0x73, 0xca]

/-- `keygen-0.d` (11-byte Zcash diversifier) from `vectors/xiphos768.json`. -/
def keygen0DivBytes : List UInt8 :=
  [0x0d, 0x59, 0x4e, 0x17, 0xf1, 0xda, 0xbb, 0x1e, 0x32, 0x52, 0x2f]

/-- `keygen-0.pk[960..992]` (32-byte diversified matrix seed `ρ_d`) from
`vectors/xiphos768.json`. -/
def keygen0MatSeedBytes : List UInt8 :=
  [0xd7, 0xd1, 0xbe, 0x0d, 0xe9, 0x99, 0xf7, 0xe5, 0xc4, 0x4a, 0x81, 0x5d, 0x65, 0xf3, 0x60, 0x22,
   0x2d, 0x39, 0x21, 0x5a, 0x61, 0x8c, 0x28, 0xf3, 0x70, 0x35, 0xfc, 0xa5, 0x6e, 0x04, 0x8e, 0x4a]

/-- `encap-0.randomness` (32-byte encapsulated message) from `vectors/xiphos768.json`. -/
def encap0RandomnessBytes : List UInt8 :=
  [0x88, 0x83, 0xd3, 0xa5, 0xa2, 0xdf, 0x42, 0x5b, 0xd3, 0x07, 0xb9, 0x2b, 0xf1, 0x20, 0x16, 0x4b,
   0x87, 0x09, 0x13, 0x56, 0x5f, 0x7b, 0x5e, 0x67, 0xc8, 0x07, 0xb5, 0x6e, 0x42, 0x9d, 0x2f, 0xf4]

/-- Fixed-length `ByteArr 32` view of `keygen0SkBytes`. -/
def keygen0SkByteArr : ByteArr 32 :=
  Vector.ofFn fun i : Fin 32 => keygen0SkBytes.getD i.val 0

/-- Fixed-length `ByteArr 11` view of `keygen0DivBytes`. -/
def keygen0DivByteArr : ByteArr 11 :=
  Vector.ofFn fun i : Fin 11 => keygen0DivBytes.getD i.val 0

/-- Fixed-length `ByteArr 32` view of `keygen0MatSeedBytes`. -/
def keygen0MatSeedByteArr : ByteArr 32 :=
  Vector.ofFn fun i : Fin 32 => keygen0MatSeedBytes.getD i.val 0

/-- Fixed-length `ByteArr 32` view of `encap0RandomnessBytes`. -/
def encap0RandomnessByteArr : ByteArr 32 :=
  Vector.ofFn fun i : Fin 32 => encap0RandomnessBytes.getD i.val 0

/-! ## `CompressToR10`, `CompressToRt`, and `DecodeMsg` differential vectors -/

/-- Pinned `(input mod 8192, expected mod 1024)` pairs for `CompressToR10`, covering rounding
boundaries around `0`, `4`, `4096`, wrap-around at `8188..8191`, and interior values
(`vendor/kopis/src/pke.rs:compress_to_r10`). -/
def compressToR10Vectors : List (Nat × Nat) :=
  [(0, 0), (1, 0), (3, 0), (4, 1), (5, 1), (7, 1), (8, 1), (11, 1), (12, 2),
   (1234, 154), (2718, 340), (3141, 393),
   (4091, 511), (4092, 512), (4095, 512), (4096, 512), (4099, 512), (4100, 513),
   (5678, 710), (6543, 818), (7777, 972),
   (8183, 1023), (8184, 1023), (8187, 1023), (8188, 0), (8189, 0), (8190, 0), (8191, 0)]

/-- `Vector.get` agrees with `GetElem` indexing at `i.val`. -/
private theorem vector_get_eq {α : Type*} {n : ℕ} (v : Vector α n) (i : Fin n) :
    v.get i = v[i.val] := rfl

/-- Equality in `ZMod m` reduces to `Nat` equality on `.val` (for `NeZero m`). -/
private theorem zmod_eq_of_val_eq {m : ℕ} [NeZero m] {a b : ZMod m}
    (h : a.val = b.val) : a = b :=
  ZMod.val_injective m h

/-- **Rust differential match for `CompressToR10`.** `compressToRpCoeff` agrees with
`vendor/kopis/src/pke.rs:compress_to_r10` on all 28 pinned boundary and interior `ZMod 8192`
coefficients for both `xiphos768Params` and `xiphos1024Params`. -/
theorem compressToR10_matches_rust :
    (∀ p ∈ compressToR10Vectors,
      compressToRpCoeff xiphos768Params (p.1 : ZMod 8192) = (p.2 : ZMod 1024)) ∧
    (∀ p ∈ compressToR10Vectors,
      compressToRpCoeff xiphos1024Params (p.1 : ZMod 8192) = (p.2 : ZMod 1024)) := by
  refine ⟨fun p hp => zmod_eq_of_val_eq ?_, fun p hp => zmod_eq_of_val_eq ?_⟩
  · revert p hp; decide
  · revert p hp; decide

/-- Pinned `(input mod 1024, expected mod 16)` pairs for Kopis-768 `CompressToRt` (`t = 4`,
`h₁ = 4`, shift `6`), covering transitions at `60, 124, 508, 956, 1020` and interior values
(`vendor/kopis/src/pke.rs:compress_to_rt`). -/
def compressToRT768Vectors : List (Nat × Nat) :=
  [(0, 0), (3, 0), (4, 0), (59, 0), (60, 1), (63, 1), (64, 1), (123, 1), (124, 2), (137, 2),
   (255, 4), (256, 4), (419, 6), (507, 7), (508, 8), (512, 8), (683, 10), (767, 12), (768, 12),
   (888, 13), (955, 14), (956, 15), (1019, 15), (1020, 0), (1021, 0), (1023, 0)]

/-- **Rust differential match for Kopis-768 `CompressToRt` (`t = 4`).** `compressToRTCoeff`
agrees with `compress_to_rt::<4>` on all 26 pinned `ZMod 1024` coefficients. -/
theorem compressToRT768_matches_rust :
    ∀ p ∈ compressToRT768Vectors,
      compressToRTCoeff xiphos768Params (p.1 : ZMod 1024) = (p.2 : ZMod 16) := by
  intro p hp
  apply zmod_eq_of_val_eq
  revert p hp
  decide

/-- Pinned `(input mod 1024, expected mod 64)` pairs for Kopis-1024 `CompressToRt` (`t = 6`,
`h₁ = 4`, shift `4`), covering transitions at `12, 28, 252, 508, 1004, 1020` and interior values
(`vendor/kopis/src/pke.rs:compress_to_rt`). -/
def compressToRT1024Vectors : List (Nat × Nat) :=
  [(0, 0), (3, 0), (4, 0), (11, 0), (12, 1), (15, 1), (16, 1), (27, 1), (28, 2), (137, 8),
   (251, 15), (252, 16), (256, 16), (419, 26), (507, 31), (508, 32), (512, 32), (683, 42),
   (767, 48), (768, 48), (888, 55), (1003, 62), (1004, 63), (1019, 63),
   (1020, 0), (1021, 0), (1023, 0)]

/-- **Rust differential match for Kopis-1024 `CompressToRt` (`t = 6`).** `compressToRTCoeff`
agrees with `compress_to_rt::<6>` on all 27 pinned `ZMod 1024` coefficients. -/
theorem compressToRT1024_matches_rust :
    ∀ p ∈ compressToRT1024Vectors,
      compressToRTCoeff xiphos1024Params (p.1 : ZMod 1024) = (p.2 : ZMod 64) := by
  intro p hp
  apply zmod_eq_of_val_eq
  revert p hp
  decide

/-- Pinned `(input mod 1024, expected bit)` pairs for Kopis-768 `DecodeMsg` (`t = 4`, `h₂ = 228`),
covering quarter-modulus boundaries (`255..257`, `767..769`) and exact flip points
(`283/284` and `795/796`, `vendor/kopis/src/pke.rs:decode_msg`). -/
def decodeMsg768Vectors : List (Nat × Nat) :=
  [(0, 0), (255, 0), (256, 0), (257, 0), (282, 0), (283, 0), (284, 1), (285, 1),
   (511, 1), (512, 1), (513, 1), (767, 1), (768, 1), (769, 1),
   (794, 1), (795, 1), (796, 0), (797, 0), (1023, 0)]

/-- **Rust differential match for Kopis-768 `DecodeMsg` (`h₂ = 228`).** `decodeMsgCoeff` agrees
with `decode_msg::<4>` on all 19 pinned threshold and interior `ZMod 1024` coefficients. -/
theorem decodeMsg768_matches_rust :
    ∀ p ∈ decodeMsg768Vectors,
      decodeMsgCoeff xiphos768Params (p.1 : ZMod 1024) = (p.2 : ZMod 2) := by
  decide

/-- Pinned `(input mod 1024, expected bit)` pairs for Kopis-1024 `DecodeMsg` (`t = 6`, `h₂ = 252`),
covering quarter-modulus boundaries (`255..257`, `767..769`) and exact flip points
(`259/260` and `771/772`, `vendor/kopis/src/pke.rs:decode_msg`). -/
def decodeMsg1024Vectors : List (Nat × Nat) :=
  [(0, 0), (255, 0), (256, 0), (257, 0), (258, 0), (259, 0), (260, 1), (261, 1),
   (511, 1), (512, 1), (513, 1), (767, 1), (768, 1), (769, 1),
   (770, 1), (771, 1), (772, 0), (773, 0), (1023, 0)]

/-- **Rust differential match for Kopis-1024 `DecodeMsg` (`h₂ = 252`).** `decodeMsgCoeff` agrees
with `decode_msg::<6>` on all 19 pinned threshold and interior `ZMod 1024` coefficients. -/
theorem decodeMsg1024_matches_rust :
    ∀ p ∈ decodeMsg1024Vectors,
      decodeMsgCoeff xiphos1024Params (p.1 : ZMod 1024) = (p.2 : ZMod 2) := by
  decide

/-! ## Bit-packing serialization vectors (10-bit, 4-bit, 6-bit, 1-bit) and wire slices -/

/-- Pinned 5-byte ↔ 4-coefficient 10-bit packing vectors `(label, 5 bytes, 4 coeffs mod 1024)`
extracted from `keygen-0.pk`, `encap-0.ct`, `encap-3.ct`, and `encap-3.pk` in
`vectors/xiphos768.json` (`vendor/kopis/src/ser.rs:deserialize_10`, `serialize_10`). -/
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

/-- Check both `unpack10Group` and `pack10Group` against a `(5 bytes, 4 coeffs)` test entry. -/
def checkPack10Entry (bs : List UInt8) (cs : List Nat) : Bool :=
  match bs, cs with
  | [b0, b1, b2, b3, b4], [c0, c1, c2, c3] =>
    let d0 : ZMod 1024 := (c0 : ZMod 1024)
    let d1 : ZMod 1024 := (c1 : ZMod 1024)
    let d2 : ZMod 1024 := (c2 : ZMod 1024)
    let d3 : ZMod 1024 := (c3 : ZMod 1024)
    decide (unpack10Group b0 b1 b2 b3 b4 ⟨0, by omega⟩ = d0) &&
    decide (unpack10Group b0 b1 b2 b3 b4 ⟨1, by omega⟩ = d1) &&
    decide (unpack10Group b0 b1 b2 b3 b4 ⟨2, by omega⟩ = d2) &&
    decide (unpack10Group b0 b1 b2 b3 b4 ⟨3, by omega⟩ = d3) &&
    decide (pack10Group d0 d1 d2 d3 ⟨0, by omega⟩ = b0) &&
    decide (pack10Group d0 d1 d2 d3 ⟨1, by omega⟩ = b1) &&
    decide (pack10Group d0 d1 d2 d3 ⟨2, by omega⟩ = b2) &&
    decide (pack10Group d0 d1 d2 d3 ⟨3, by omega⟩ = b3) &&
    decide (pack10Group d0 d1 d2 d3 ⟨4, by omega⟩ = b4)
  | _, _ => false

/-- **Rust differential match for 10-bit block packing.** Both `unpack10Group` and `pack10Group`
agree bit-for-bit with `deserialize_10` and `serialize_10` across all 10 real 5-byte slices from
`keygen-0.pk`, `encap-0.ct`, `encap-3.ct`, and `encap-3.pk`. -/
theorem pack10Group_vectors_match_rust :
    ∀ v ∈ pack10GroupVectors, checkPack10Entry v.2.1 v.2.2 = true := by
  decide

/-- First 10 bytes of `keygen-0.pk` (`270cbd8b63f2d23335f6`), encoding two 10-bit groups. -/
def keygen0PkPrefix10Bytes : List UInt8 :=
  [0x27, 0x0c, 0xbd, 0x8b, 0x63, 0xf2, 0xd2, 0x33, 0x35, 0xf6]

/-- Eight `ZMod 1024` coefficients unpacked from `keygen0PkPrefix10Bytes`. -/
def keygen0PkPrefix8Coeffs : List Nat :=
  [39, 835, 187, 398, 754, 244, 851, 984]

/-- Full `ByteArr 320` obtained by tiling `keygen0PkPrefix10Bytes` across all 32 ten-byte
blocks, allowing full-polynomial verification of `serializeElem10` and `deserializeElem10`. -/
def elem10PeriodicBytes : ByteArr 320 :=
  Vector.ofFn fun idx : Fin 320 => keygen0PkPrefix10Bytes.getD (idx.val % 10) 0

/-- Full `Poly (ZMod 1024) 256` obtained by tiling `keygen0PkPrefix8Coeffs` across all 32
eight-coefficient blocks. -/
def elem10PeriodicPoly : Poly (ZMod 1024) 256 :=
  ⟨fun idx : Fin 256 => (keygen0PkPrefix8Coeffs.getD (idx.val % 8) 0 : ZMod 1024)⟩

/-- **Full-polynomial `serializeElem10` / `deserializeElem10` differential match.** On the full
320-byte / 256-coefficient tiling of `keygen-0.pk[0..10]`, `deserializeElem10` recovers
`elem10PeriodicPoly` and `serializeElem10` recovers `elem10PeriodicBytes`. -/
theorem elem10_full_periodic_matches_rust :
    deserializeElem10 elem10PeriodicBytes = elem10PeriodicPoly ∧
      serializeElem10 elem10PeriodicPoly = elem10PeriodicBytes := by
  have hdeser : deserializeElem10 elem10PeriodicBytes = elem10PeriodicPoly := by
    ext ⟨i, hi⟩
    simp only [deserializeElem10, elem10PeriodicBytes, elem10PeriodicPoly, Vector.getElem_ofFn]
    have hmod8 : i % 8 = 0 ∨ i % 8 = 1 ∨ i % 8 = 2 ∨ i % 8 = 3 ∨
        i % 8 = 4 ∨ i % 8 = 5 ∨ i % 8 = 6 ∨ i % 8 = 7 := by omega
    rcases hmod8 with h | h | h | h | h | h | h | h
    · have h0 : 5 * (i / 4) % 10 = 0 := by omega
      have h1 : (5 * (i / 4) + 1) % 10 = 1 := by omega
      have h2 : (5 * (i / 4) + 2) % 10 = 2 := by omega
      have h3 : (5 * (i / 4) + 3) % 10 = 3 := by omega
      have h4 : (5 * (i / 4) + 4) % 10 = 4 := by omega
      have hq : i % 4 = 0 := by omega
      simp only [h0, h1, h2, h3, h4, hq, h]; rfl
    · have h0 : 5 * (i / 4) % 10 = 0 := by omega
      have h1 : (5 * (i / 4) + 1) % 10 = 1 := by omega
      have h2 : (5 * (i / 4) + 2) % 10 = 2 := by omega
      have h3 : (5 * (i / 4) + 3) % 10 = 3 := by omega
      have h4 : (5 * (i / 4) + 4) % 10 = 4 := by omega
      have hq : i % 4 = 1 := by omega
      simp only [h0, h1, h2, h3, h4, hq, h]; rfl
    · have h0 : 5 * (i / 4) % 10 = 0 := by omega
      have h1 : (5 * (i / 4) + 1) % 10 = 1 := by omega
      have h2 : (5 * (i / 4) + 2) % 10 = 2 := by omega
      have h3 : (5 * (i / 4) + 3) % 10 = 3 := by omega
      have h4 : (5 * (i / 4) + 4) % 10 = 4 := by omega
      have hq : i % 4 = 2 := by omega
      simp only [h0, h1, h2, h3, h4, hq, h]; rfl
    · have h0 : 5 * (i / 4) % 10 = 0 := by omega
      have h1 : (5 * (i / 4) + 1) % 10 = 1 := by omega
      have h2 : (5 * (i / 4) + 2) % 10 = 2 := by omega
      have h3 : (5 * (i / 4) + 3) % 10 = 3 := by omega
      have h4 : (5 * (i / 4) + 4) % 10 = 4 := by omega
      have hq : i % 4 = 3 := by omega
      simp only [h0, h1, h2, h3, h4, hq, h]; rfl
    · have h0 : 5 * (i / 4) % 10 = 5 := by omega
      have h1 : (5 * (i / 4) + 1) % 10 = 6 := by omega
      have h2 : (5 * (i / 4) + 2) % 10 = 7 := by omega
      have h3 : (5 * (i / 4) + 3) % 10 = 8 := by omega
      have h4 : (5 * (i / 4) + 4) % 10 = 9 := by omega
      have hq : i % 4 = 0 := by omega
      simp only [h0, h1, h2, h3, h4, hq, h]; rfl
    · have h0 : 5 * (i / 4) % 10 = 5 := by omega
      have h1 : (5 * (i / 4) + 1) % 10 = 6 := by omega
      have h2 : (5 * (i / 4) + 2) % 10 = 7 := by omega
      have h3 : (5 * (i / 4) + 3) % 10 = 8 := by omega
      have h4 : (5 * (i / 4) + 4) % 10 = 9 := by omega
      have hq : i % 4 = 1 := by omega
      simp only [h0, h1, h2, h3, h4, hq, h]; rfl
    · have h0 : 5 * (i / 4) % 10 = 5 := by omega
      have h1 : (5 * (i / 4) + 1) % 10 = 6 := by omega
      have h2 : (5 * (i / 4) + 2) % 10 = 7 := by omega
      have h3 : (5 * (i / 4) + 3) % 10 = 8 := by omega
      have h4 : (5 * (i / 4) + 4) % 10 = 9 := by omega
      have hq : i % 4 = 2 := by omega
      simp only [h0, h1, h2, h3, h4, hq, h]; rfl
    · have h0 : 5 * (i / 4) % 10 = 5 := by omega
      have h1 : (5 * (i / 4) + 1) % 10 = 6 := by omega
      have h2 : (5 * (i / 4) + 2) % 10 = 7 := by omega
      have h3 : (5 * (i / 4) + 3) % 10 = 8 := by omega
      have h4 : (5 * (i / 4) + 4) % 10 = 9 := by omega
      have hq : i % 4 = 3 := by omega
      simp only [h0, h1, h2, h3, h4, hq, h]; rfl
  refine ⟨hdeser, ?_⟩
  rw [← hdeser, serializeElem10_deserializeElem10]

/-- Full 992-byte all-`0xff` public key from `encap-3` of `vectors/xiphos768.json`. -/
def encap3PkBytes : ByteArr 992 := Vector.replicate 992 0xff

/-- Unpacked `(vecB, matSeed)` corresponding to `encap3PkBytes`: every coefficient of `vecB`
equals `1023` (`-1` mod `1024`) and `matSeed` is 32 bytes of `0xff`. -/
def encap3PkUnpacked : VecR (ZMod 1024) 256 3 × ByteArr 32 :=
  (fun _ => ⟨fun _ => (1023 : ZMod 1024)⟩, Vector.replicate 32 0xff)

/-- **Full 992-byte `encap-3` public-key differential match.** `deserializePk768` unpacks the
all-`0xff` `encap-3` public key to all-`1023` coefficients and an all-`0xff` 32-byte matrix seed,
and `serializePk768` recovers the exact 992-byte key. -/
theorem encap3_pk_992_matches_rust :
    deserializePk768 encap3PkBytes = encap3PkUnpacked ∧
      serializePk768 encap3PkUnpacked = encap3PkBytes := by
  have hdeser : deserializePk768 encap3PkBytes = encap3PkUnpacked := by
    apply Prod.ext
    · funext ell
      ext ⟨i, hi⟩
      simp only [deserializePk768, encap3PkBytes, encap3PkUnpacked, splitBytes, deserializeVec10,
        deserializeElem10, vector_get_eq, Vector.getElem_ofFn, Vector.getElem_replicate]
      have hq : i % 4 = 0 ∨ i % 4 = 1 ∨ i % 4 = 2 ∨ i % 4 = 3 := by omega
      rcases hq with h | h | h | h <;> simp only [h] <;> rfl
    · apply byteArr_ext
      intro i hi
      simp [deserializePk768, encap3PkBytes, encap3PkUnpacked, splitBytes]
  refine ⟨hdeser, ?_⟩
  rw [← hdeser, serializePk768_deserializePk768]

/-- Full 992-byte `keygen-0` spliced public key carrying the exact bytes of `keygen-0.pk` at
poly-0 head (`0..10`), poly-1 head (`320..325`), poly-2 head (`640..645`), poly-2 tail
(`955..960`), and the full 32-byte `mat_seed` (`960..992`), zero-padded elsewhere. -/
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

/-- Direct coefficient extraction formula for `deserializePk768` at vector index `ell` and degree
`idx`, avoiding unfolding `Vector.ofFn` across all 992 bytes. -/
private theorem deserializePk768_vecB_coeff (bs : ByteArr 992) (ell : Fin 3) (idx : Fin 256) :
    ((deserializePk768 bs).1 ell).coeff idx =
      let o := ell.val * 320 + 5 * (idx.val / 4)
      unpack10Group
        (bs[o]'(by omega)) (bs[o + 1]'(by omega)) (bs[o + 2]'(by omega))
        (bs[o + 3]'(by omega)) (bs[o + 4]'(by omega))
        ⟨idx.val % 4, Nat.mod_lt _ (by omega)⟩ := by
  unfold deserializePk768 splitBytes deserializeVec10 deserializeElem10
  dsimp only
  simp only [vector_get_eq, Vector.getElem_ofFn, Nat.add_assoc]

/-- **Full 992-byte `keygen-0` public-key wire-layout match.** `deserializePk768` unpacks the
exact `ZMod 1024` coefficients across all three vector polynomials (`vecB 0` at `0..7`, `vecB 1`
at `0..3`, `vecB 2` at `0..3` and `252..255`) and extracts the exact 32-byte `mat_seed` tail
`keygen0MatSeedByteArr`. -/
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
  · rw [deserializePk768_vecB_coeff]; simp only [keygen0PkSpliceBytes, Vector.getElem_ofFn]; rfl
  · rw [deserializePk768_vecB_coeff]; simp only [keygen0PkSpliceBytes, Vector.getElem_ofFn]; rfl
  · rw [deserializePk768_vecB_coeff]; simp only [keygen0PkSpliceBytes, Vector.getElem_ofFn]; rfl
  · rw [deserializePk768_vecB_coeff]; simp only [keygen0PkSpliceBytes, Vector.getElem_ofFn]; rfl
  · rw [deserializePk768_vecB_coeff]; simp only [keygen0PkSpliceBytes, Vector.getElem_ofFn]; rfl
  · rw [deserializePk768_vecB_coeff]; simp only [keygen0PkSpliceBytes, Vector.getElem_ofFn]; rfl
  · rw [deserializePk768_vecB_coeff]; simp only [keygen0PkSpliceBytes, Vector.getElem_ofFn]; rfl
  · rw [deserializePk768_vecB_coeff]; simp only [keygen0PkSpliceBytes, Vector.getElem_ofFn]; rfl
  · rw [deserializePk768_vecB_coeff]; simp only [keygen0PkSpliceBytes, Vector.getElem_ofFn]; rfl
  · rw [deserializePk768_vecB_coeff]; simp only [keygen0PkSpliceBytes, Vector.getElem_ofFn]; rfl
  · rw [deserializePk768_vecB_coeff]; simp only [keygen0PkSpliceBytes, Vector.getElem_ofFn]; rfl
  · rw [deserializePk768_vecB_coeff]; simp only [keygen0PkSpliceBytes, Vector.getElem_ofFn]; rfl
  · rw [deserializePk768_vecB_coeff]; simp only [keygen0PkSpliceBytes, Vector.getElem_ofFn]; rfl
  · rw [deserializePk768_vecB_coeff]; simp only [keygen0PkSpliceBytes, Vector.getElem_ofFn]; rfl
  · rw [deserializePk768_vecB_coeff]; simp only [keygen0PkSpliceBytes, Vector.getElem_ofFn]; rfl
  · rw [deserializePk768_vecB_coeff]; simp only [keygen0PkSpliceBytes, Vector.getElem_ofFn]; rfl
  · rw [deserializePk768_vecB_coeff]; simp only [keygen0PkSpliceBytes, Vector.getElem_ofFn]; rfl
  · rw [deserializePk768_vecB_coeff]; simp only [keygen0PkSpliceBytes, Vector.getElem_ofFn]; rfl
  · rw [deserializePk768_vecB_coeff]; simp only [keygen0PkSpliceBytes, Vector.getElem_ofFn]; rfl
  · rw [deserializePk768_vecB_coeff]; simp only [keygen0PkSpliceBytes, Vector.getElem_ofFn]; rfl
  · apply byteArr_ext
    intro i hi
    simp only [deserializePk768, splitBytes, keygen0PkSpliceBytes, keygen0MatSeedByteArr,
      Vector.getElem_ofFn]
    have h1 : ¬ (960 + i < 10) := by omega
    have h2 : ¬ (320 ≤ 960 + i ∧ 960 + i < 325) := by omega
    have h3 : ¬ (640 ≤ 960 + i ∧ 960 + i < 645) := by omega
    have h5 : 960 ≤ 960 + i := by omega
    have hsub : 960 + i - 960 = i := by omega
    simp [h1, h2, h3, h5, hsub]

/-- Pinned 8-byte ↔ 16-coefficient 4-bit packing slices from `encap-0.ct[960..1088]` and
`encap-3.ct[960..1088]` in `vectors/xiphos768.json`
(`vendor/kopis/src/ser.rs:deserialize_generic::<256, 4>`, `serialize_generic::<4>`). -/
def elem4SliceVectors : List (String × List UInt8 × List Nat) :=
  [("encap-0.ct[960..968]",
    [0x2a, 0xed, 0xd7, 0x52, 0xe5, 0x86, 0x8c, 0x23],
    [10, 2, 13, 14, 7, 13, 2, 5, 5, 14, 6, 8, 12, 8, 3, 2]),
   ("encap-0.ct[1080..1088]",
    [0xf6, 0x61, 0xba, 0xeb, 0xbf, 0xb2, 0x55, 0xb0],
    [6, 15, 1, 6, 10, 11, 11, 14, 15, 11, 2, 11, 5, 5, 0, 11]),
   ("encap-3.ct[960..968]",
    [0x88, 0x00, 0x00, 0x00, 0x80, 0x08, 0x08, 0x08],
    [8, 8, 0, 0, 0, 0, 0, 0, 0, 8, 8, 0, 8, 0, 8, 0]),
   ("encap-3.ct[1080..1088]",
    [0x7f, 0xf7, 0xff, 0x7f, 0xff, 0xf8, 0x7f, 0x77],
    [15, 7, 7, 15, 15, 15, 15, 7, 15, 15, 8, 15, 15, 7, 7, 7])]

/-- Full `ByteArr 128` tiling `encap-0.ct[960..968]` across all 16 eight-byte blocks. -/
def encap0CmPeriodicBytes : ByteArr 128 :=
  Vector.ofFn fun idx : Fin 128 =>
    ([0x2a, 0xed, 0xd7, 0x52, 0xe5, 0x86, 0x8c, 0x23] : List UInt8).getD (idx.val % 8) 0

/-- Full `Poly (ZMod 16) 256` tiling the 16 unpacked `encap-0` `cm` coefficients across
16 blocks. -/
def encap0CmPeriodicPoly : Poly (ZMod 16) 256 :=
  ⟨fun idx : Fin 256 =>
    (([10, 2, 13, 14, 7, 13, 2, 5, 5, 14, 6, 8, 12, 8, 3, 2] : List Nat).getD
      (idx.val % 16) 0 : ZMod 16)⟩

/-- **Full-polynomial 4-bit `serializeElem4` / `deserializeElem4` match on `encap-0` `cm`.**
`deserializeElem4` recovers `encap0CmPeriodicPoly` across all 256 coefficients and `serializeElem4`
recovers `encap0CmPeriodicBytes` across all 128 bytes. -/
theorem elem4_encap0_full_matches_rust :
    deserializeElem4 encap0CmPeriodicBytes = encap0CmPeriodicPoly ∧
      serializeElem4 encap0CmPeriodicPoly = encap0CmPeriodicBytes := by
  have hdeser : deserializeElem4 encap0CmPeriodicBytes = encap0CmPeriodicPoly := by
    ext ⟨i, hi⟩
    simp only [deserializeElem4, encap0CmPeriodicBytes, encap0CmPeriodicPoly, Vector.getElem_ofFn]
    have hmod16 : i % 16 = 0 ∨ i % 16 = 1 ∨ i % 16 = 2 ∨ i % 16 = 3 ∨
        i % 16 = 4 ∨ i % 16 = 5 ∨ i % 16 = 6 ∨ i % 16 = 7 ∨
        i % 16 = 8 ∨ i % 16 = 9 ∨ i % 16 = 10 ∨ i % 16 = 11 ∨
        i % 16 = 12 ∨ i % 16 = 13 ∨ i % 16 = 14 ∨ i % 16 = 15 := by omega
    rcases hmod16 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    · have hd : (i / 2) % 8 = 0 := by omega
      have hp : i % 2 = 0 := by omega
      simp only [hd, hp, h]; rfl
    · have hd : (i / 2) % 8 = 0 := by omega
      have hp : i % 2 = 1 := by omega
      simp only [hd, hp, h]; rfl
    · have hd : (i / 2) % 8 = 1 := by omega
      have hp : i % 2 = 0 := by omega
      simp only [hd, hp, h]; rfl
    · have hd : (i / 2) % 8 = 1 := by omega
      have hp : i % 2 = 1 := by omega
      simp only [hd, hp, h]; rfl
    · have hd : (i / 2) % 8 = 2 := by omega
      have hp : i % 2 = 0 := by omega
      simp only [hd, hp, h]; rfl
    · have hd : (i / 2) % 8 = 2 := by omega
      have hp : i % 2 = 1 := by omega
      simp only [hd, hp, h]; rfl
    · have hd : (i / 2) % 8 = 3 := by omega
      have hp : i % 2 = 0 := by omega
      simp only [hd, hp, h]; rfl
    · have hd : (i / 2) % 8 = 3 := by omega
      have hp : i % 2 = 1 := by omega
      simp only [hd, hp, h]; rfl
    · have hd : (i / 2) % 8 = 4 := by omega
      have hp : i % 2 = 0 := by omega
      simp only [hd, hp, h]; rfl
    · have hd : (i / 2) % 8 = 4 := by omega
      have hp : i % 2 = 1 := by omega
      simp only [hd, hp, h]; rfl
    · have hd : (i / 2) % 8 = 5 := by omega
      have hp : i % 2 = 0 := by omega
      simp only [hd, hp, h]; rfl
    · have hd : (i / 2) % 8 = 5 := by omega
      have hp : i % 2 = 1 := by omega
      simp only [hd, hp, h]; rfl
    · have hd : (i / 2) % 8 = 6 := by omega
      have hp : i % 2 = 0 := by omega
      simp only [hd, hp, h]; rfl
    · have hd : (i / 2) % 8 = 6 := by omega
      have hp : i % 2 = 1 := by omega
      simp only [hd, hp, h]; rfl
    · have hd : (i / 2) % 8 = 7 := by omega
      have hp : i % 2 = 0 := by omega
      simp only [hd, hp, h]; rfl
    · have hd : (i / 2) % 8 = 7 := by omega
      have hp : i % 2 = 1 := by omega
      simp only [hd, hp, h]; rfl
  refine ⟨hdeser, ?_⟩
  rw [← hdeser, serializeElem4_deserializeElem4]

/-- Check one 4-bit `(byte, low nibble, high nibble)` triple against `serializeElem4` /
`deserializeElem4` arithmetic. -/
def checkElem4Slice (bs : List UInt8) (cs : List Nat) : Bool :=
  match bs, cs with
  | [], [] => true
  | b :: bs', c0 :: c1 :: cs' =>
    decide (((b.toNat % 16 : Nat) : ZMod 16) = (c0 : ZMod 16)) &&
    decide (((b.toNat / 16 : Nat) : ZMod 16) = (c1 : ZMod 16)) &&
    decide (UInt8.ofNat (c0 + c1 * 16) = b) &&
    checkElem4Slice bs' cs'
  | _, _ => false

/-- **Rust differential match for all 4-bit `cm` slices.** Both nibble unpacking and byte
re-packing match `encap-0` and `encap-3` ciphertext heads and tails. -/
theorem elem4_slices_match_rust :
    ∀ v ∈ elem4SliceVectors, checkElem4Slice v.2.1 v.2.2 = true := by
  decide

/-- Full 1088-byte `encap-0` spliced ciphertext carrying the exact bytes of `encap-0.ct` at
`vecBPrime[0]` head (`0..5`), `vecBPrime[1]` head (`320..325`), `vecBPrime[2]` head (`640..645`),
`cm` head (`960..968`), and `cm` tail (`1080..1088`). -/
def encap0CtSpliceBytes : ByteArr 1088 :=
  Vector.ofFn fun idx : Fin 1088 =>
    if idx.val < 5 then
      ([0x6e, 0x47, 0x7c, 0x33, 0x1a] : List UInt8).getD idx.val 0
    else if 320 ≤ idx.val ∧ idx.val < 325 then
      ([0xa8, 0xf5, 0x91, 0x2c, 0x7d] : List UInt8).getD (idx.val - 320) 0
    else if 640 ≤ idx.val ∧ idx.val < 645 then
      ([0xc4, 0x35, 0x95, 0x9d, 0x3e] : List UInt8).getD (idx.val - 640) 0
    else if 960 ≤ idx.val ∧ idx.val < 968 then
      ([0x2a, 0xed, 0xd7, 0x52, 0xe5, 0x86, 0x8c, 0x23] : List UInt8).getD (idx.val - 960) 0
    else if 1080 ≤ idx.val then
      ([0xf6, 0x61, 0xba, 0xeb, 0xbf, 0xb2, 0x55, 0xb0] : List UInt8).getD (idx.val - 1080) 0
    else 0

/-- Direct `vecBPrime` coefficient extraction for `deserializeCt768`, avoiding unfolding
`Vector.ofFn` across all 1088 bytes. -/
private theorem deserializeCt768_vecBPrime_coeff (bs : ByteArr 1088)
    (ell : Fin 3) (idx : Fin 256) :
    ((deserializeCt768 bs).vecBPrime ell).coeff idx =
      let o := ell.val * 320 + 5 * (idx.val / 4)
      unpack10Group
        (bs[o]'(by omega)) (bs[o + 1]'(by omega)) (bs[o + 2]'(by omega))
        (bs[o + 3]'(by omega)) (bs[o + 4]'(by omega))
        ⟨idx.val % 4, Nat.mod_lt _ (by omega)⟩ := by
  unfold deserializeCt768 splitBytes deserializeVec10 deserializeElem10
  dsimp only
  simp only [vector_get_eq, Vector.getElem_ofFn, Nat.add_assoc]
  rfl

/-- Direct `cm` coefficient extraction for `deserializeCt768`, avoiding unfolding `Vector.ofFn`
across all 1088 bytes. -/
private theorem deserializeCt768_cm_coeff (bs : ByteArr 1088) (idx : Fin 256) :
    (deserializeCt768 bs).cm.coeff idx =
      let b := (bs[960 + idx.val / 2]'(by omega)).toNat
      if idx.val % 2 = 0 then ((b % 16 : ℕ) : ZMod 16) else ((b / 16 : ℕ) : ZMod 16) := by
  unfold deserializeCt768 splitBytes deserializeElem4
  dsimp only
  simp only [Vector.getElem_ofFn]
  rfl

/-- **Full 1088-byte `encap-0` ciphertext wire-layout match.** `deserializeCt768` unpacks the
exact `vecBPrime` coefficients across all three polynomials and the exact `cm` head and tail
coefficients from `encap0CtSpliceBytes`. -/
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
  all_goals
    first
    | (rw [deserializeCt768_vecBPrime_coeff]
       simp only [encap0CtSpliceBytes, Vector.getElem_ofFn]; rfl)
    | (rw [deserializeCt768_cm_coeff]; simp only [encap0CtSpliceBytes, Vector.getElem_ofFn]; rfl)

/-- Pinned 3-byte ↔ 4-coefficient 6-bit packing vectors `(label, 3 bytes, 4 coeffs mod 64)`
covering bit-field isolation masks and `encap-0.ct[960..966]` bytes
(`vendor/kopis/src/ser.rs:deserialize_generic::<256, 6>`, `serialize_generic::<6>`). -/
def pack6GroupVectors : List (String × List UInt8 × List Nat) :=
  [("zero",                 [0x00, 0x00, 0x00], [0, 0, 0, 0]),
   ("all-ff",               [0xff, 0xff, 0xff], [63, 63, 63, 63]),
   ("c0-mask",              [0x3f, 0x00, 0x00], [63, 0, 0, 0]),
   ("c1-mask",              [0xc0, 0x0f, 0x00], [0, 63, 0, 0]),
   ("c2-mask",              [0x00, 0xf0, 0x03], [0, 0, 63, 0]),
   ("c3-mask",              [0x00, 0x00, 0xfc], [0, 0, 0, 63]),
   ("encap-0.ct[960..963]", [0x2a, 0xed, 0xd7], [42, 52, 62, 53]),
   ("encap-0.ct[963..966]", [0x52, 0xe5, 0x86], [18, 21, 46, 33])]

/-- Check both `unpack6Group` and `pack6Group` against a `(3 bytes, 4 coeffs)` test entry. -/
def checkPack6Entry (bs : List UInt8) (cs : List Nat) : Bool :=
  match bs, cs with
  | [b0, b1, b2], [c0, c1, c2, c3] =>
    let d0 : ZMod 64 := (c0 : ZMod 64)
    let d1 : ZMod 64 := (c1 : ZMod 64)
    let d2 : ZMod 64 := (c2 : ZMod 64)
    let d3 : ZMod 64 := (c3 : ZMod 64)
    decide (unpack6Group b0 b1 b2 ⟨0, by omega⟩ = d0) &&
    decide (unpack6Group b0 b1 b2 ⟨1, by omega⟩ = d1) &&
    decide (unpack6Group b0 b1 b2 ⟨2, by omega⟩ = d2) &&
    decide (unpack6Group b0 b1 b2 ⟨3, by omega⟩ = d3) &&
    decide (pack6Group d0 d1 d2 d3 ⟨0, by omega⟩ = b0) &&
    decide (pack6Group d0 d1 d2 d3 ⟨1, by omega⟩ = b1) &&
    decide (pack6Group d0 d1 d2 d3 ⟨2, by omega⟩ = b2)
  | _, _ => false

/-- **Rust differential match for 6-bit block packing.** Both `unpack6Group` and `pack6Group`
agree bit-for-bit with `deserialize_generic::<256, 6>` and `serialize_generic::<6>` across all 8
pinned boundary and `encap-0` 3-byte groups. -/
theorem pack6Group_vectors_match_rust :
    ∀ v ∈ pack6GroupVectors, checkPack6Entry v.2.1 v.2.2 = true := by
  decide

/-- Full `ByteArr 192` tiling `encap-0.ct[960..966]` (6 bytes) across 32 six-byte blocks. -/
def elem6PeriodicBytes : ByteArr 192 :=
  Vector.ofFn fun idx : Fin 192 =>
    ([0x2a, 0xed, 0xd7, 0x52, 0xe5, 0x86] : List UInt8).getD (idx.val % 6) 0

/-- Full `Poly (ZMod 64) 256` tiling the 8 unpacked 6-bit coefficients across 32 blocks. -/
def elem6PeriodicPoly : Poly (ZMod 64) 256 :=
  ⟨fun idx : Fin 256 =>
    (([42, 52, 62, 53, 18, 21, 46, 33] : List Nat).getD (idx.val % 8) 0 : ZMod 64)⟩

/-- **Full-polynomial 6-bit `serializeElem6` / `deserializeElem6` match.** On the full 192-byte /
256-coefficient tiling of `encap-0.ct[960..966]`, `deserializeElem6` recovers `elem6PeriodicPoly`
and `serializeElem6` recovers `elem6PeriodicBytes`. -/
theorem elem6_full_periodic_matches_rust :
    deserializeElem6 elem6PeriodicBytes = elem6PeriodicPoly ∧
      serializeElem6 elem6PeriodicPoly = elem6PeriodicBytes := by
  have hdeser : deserializeElem6 elem6PeriodicBytes = elem6PeriodicPoly := by
    ext ⟨i, hi⟩
    simp only [deserializeElem6, elem6PeriodicBytes, elem6PeriodicPoly, Vector.getElem_ofFn]
    have hmod8 : i % 8 = 0 ∨ i % 8 = 1 ∨ i % 8 = 2 ∨ i % 8 = 3 ∨
        i % 8 = 4 ∨ i % 8 = 5 ∨ i % 8 = 6 ∨ i % 8 = 7 := by omega
    rcases hmod8 with h | h | h | h | h | h | h | h
    · have h0 : 3 * (i / 4) % 6 = 0 := by omega
      have h1 : (3 * (i / 4) + 1) % 6 = 1 := by omega
      have h2 : (3 * (i / 4) + 2) % 6 = 2 := by omega
      have hq : i % 4 = 0 := by omega
      simp only [h0, h1, h2, hq, h]; rfl
    · have h0 : 3 * (i / 4) % 6 = 0 := by omega
      have h1 : (3 * (i / 4) + 1) % 6 = 1 := by omega
      have h2 : (3 * (i / 4) + 2) % 6 = 2 := by omega
      have hq : i % 4 = 1 := by omega
      simp only [h0, h1, h2, hq, h]; rfl
    · have h0 : 3 * (i / 4) % 6 = 0 := by omega
      have h1 : (3 * (i / 4) + 1) % 6 = 1 := by omega
      have h2 : (3 * (i / 4) + 2) % 6 = 2 := by omega
      have hq : i % 4 = 2 := by omega
      simp only [h0, h1, h2, hq, h]; rfl
    · have h0 : 3 * (i / 4) % 6 = 0 := by omega
      have h1 : (3 * (i / 4) + 1) % 6 = 1 := by omega
      have h2 : (3 * (i / 4) + 2) % 6 = 2 := by omega
      have hq : i % 4 = 3 := by omega
      simp only [h0, h1, h2, hq, h]; rfl
    · have h0 : 3 * (i / 4) % 6 = 3 := by omega
      have h1 : (3 * (i / 4) + 1) % 6 = 4 := by omega
      have h2 : (3 * (i / 4) + 2) % 6 = 5 := by omega
      have hq : i % 4 = 0 := by omega
      simp only [h0, h1, h2, hq, h]; rfl
    · have h0 : 3 * (i / 4) % 6 = 3 := by omega
      have h1 : (3 * (i / 4) + 1) % 6 = 4 := by omega
      have h2 : (3 * (i / 4) + 2) % 6 = 5 := by omega
      have hq : i % 4 = 1 := by omega
      simp only [h0, h1, h2, hq, h]; rfl
    · have h0 : 3 * (i / 4) % 6 = 3 := by omega
      have h1 : (3 * (i / 4) + 1) % 6 = 4 := by omega
      have h2 : (3 * (i / 4) + 2) % 6 = 5 := by omega
      have hq : i % 4 = 2 := by omega
      simp only [h0, h1, h2, hq, h]; rfl
    · have h0 : 3 * (i / 4) % 6 = 3 := by omega
      have h1 : (3 * (i / 4) + 1) % 6 = 4 := by omega
      have h2 : (3 * (i / 4) + 2) % 6 = 5 := by omega
      have hq : i % 4 = 3 := by omega
      simp only [h0, h1, h2, hq, h]; rfl
  refine ⟨hdeser, ?_⟩
  rw [← hdeser, serializeElem6_deserializeElem6]

/-- First 32 unpacked LSB-first message bits of `encap-0.randomness` (`0x88, 0x83, 0xd3, 0xa5`). -/
def encap0RandFirst32Bits : List Nat :=
  [0, 0, 0, 1, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 1, 0, 1, 1, 1, 0, 1, 0, 0, 1, 0, 1]

/-- Last 16 unpacked LSB-first message bits of `encap-0.randomness` (`0x2f, 0xf4`). -/
def encap0RandLast16Bits : List Nat :=
  [1, 1, 1, 1, 0, 1, 0, 0, 0, 0, 1, 0, 1, 1, 1, 1]

/-- **Rust differential match for 1-bit message packing (`serializeElem1` / `deserializeElem1`).**
Unpacking the real 32-byte `encap-0.randomness` yields the exact LSB-first bits in the head
(`0..31`) and tail (`240..255`), and `serializeElem1` recovers all 32 bytes identically. -/
theorem elem1_encap0_randomness_matches_rust :
    let m := deserializeElem1 encap0RandomnessByteArr
    (∀ k : Fin 32, m.coeff ⟨k.val, by omega⟩ = (encap0RandFirst32Bits.getD k.val 0 : ZMod 2)) ∧
    (∀ k : Fin 16, m.coeff ⟨240 + k.val, by omega⟩ = (encap0RandLast16Bits.getD k.val 0 : ZMod 2)) ∧
    serializeElem1 m = encap0RandomnessByteArr := by
  refine ⟨?_, ?_, serializeElem1_deserializeElem1 encap0RandomnessByteArr⟩
  · decide
  · decide

/-! ## Negacyclic polynomial multiplication in `R₁₃` and `R₁₀` -/

/-- Build a `Poly (ZMod m) n` from a list of natural-number coefficients in ascending degree
order. -/
def polyOfList {m n : ℕ} (cs : List Nat) : Poly (ZMod m) n :=
  ⟨fun i => (cs.getD i.val 0 : ZMod m)⟩

/-- Dense `n = 4` factor `a` in `R₁₃ = (ℤ/8192ℤ)[X] / (X^4 + 1)`. -/
def polyMulR13N4A : List Nat := [1234, 5678, 8191, 4096]
/-- Dense `n = 4` factor `b` in `R₁₃` (representing `3 - 2X + 4X² - 3X³`). -/
def polyMulR13N4B : List Nat := [3, 8190, 4, 8189]
/-- Expected negacyclic product `a * b` in `R₁₃` (`n = 4`). -/
def polyMulR13N4Expected : List Nat := [4356, 6371, 5865, 6724]

/-- Dense `n = 4` factor `a` in `R₁₀ = (ℤ/1024ℤ)[X] / (X^4 + 1)`. -/
def polyMulR10N4A : List Nat := [300, 700, 1023, 512]
/-- Dense `n = 4` factor `b` in `R₁₀` (representing `3 - 2X + 4X² - 3X³`). -/
def polyMulR10N4B : List Nat := [3, 1022, 4, 1021]
/-- Expected negacyclic product `a * b` in `R₁₀` (`n = 4`). -/
def polyMulR10N4Expected : List Nat := [956, 473, 309, 366]

/-- Dense `n = 8` factor `a` in `R₁₃ = (ℤ/8192ℤ)[X] / (X^8 + 1)`. -/
def polyMulR13N8A : List Nat := [100, 2000, 4095, 8191, 17, 6000, 3333, 7777]
/-- Dense `n = 8` factor `b` in `R₁₃` (representing `1 - X + 2X² - 2X³ + 3X⁴ - 3X⁵ + 4X⁶ - 4X⁷`). -/
def polyMulR13N8B : List Nat := [1, 8191, 2, 8190, 3, 8189, 4, 8188]
/-- Expected negacyclic product `a * b` in `R₁₃` (`n = 8`). -/
def polyMulR13N8Expected : List Nat := [4777, 7831, 1202, 3400, 5739, 2099, 2394, 3530]

/-- Dense `n = 8` factor `a` in `R₁₀ = (ℤ/1024ℤ)[X] / (X^8 + 1)`. -/
def polyMulR10N8A : List Nat := [100, 200, 511, 1023, 17, 600, 333, 777]
/-- Dense `n = 8` factor `b` in `R₁₀`. -/
def polyMulR10N8B : List Nat := [1, 1023, 2, 1022, 3, 1021, 4, 1020]
/-- Expected negacyclic product `a * b` in `R₁₀` (`n = 8`). -/
def polyMulR10N8Expected : List Nat := [113, 535, 746, 120, 243, 131, 114, 474]

/-- **Rust differential match for dense `n = 4` negacyclic multiplication.** `Poly.mul` matches
`schoolbook_ring_mul_acc` in both `R₁₃` (`ZMod 8192`) and `R₁₀` (`ZMod 1024`). -/
theorem polyMul_n4_matches_rust :
    (∀ k : Fin 4,
      (polyOfList (m := 8192) (n := 4) polyMulR13N4A *
        polyOfList (m := 8192) (n := 4) polyMulR13N4B).coeff k =
      (polyOfList (m := 8192) (n := 4) polyMulR13N4Expected).coeff k) ∧
    (∀ k : Fin 4,
      (polyOfList (m := 1024) (n := 4) polyMulR10N4A *
        polyOfList (m := 1024) (n := 4) polyMulR10N4B).coeff k =
      (polyOfList (m := 1024) (n := 4) polyMulR10N4Expected).coeff k) := by
  decide

/-- **Rust differential match for dense `n = 8` negacyclic multiplication.** `Poly.mul` matches
`schoolbook_ring_mul_acc` in both `R₁₃` (`ZMod 8192`) and `R₁₀` (`ZMod 1024`). -/
theorem polyMul_n8_matches_rust :
    (∀ k : Fin 8,
      (polyOfList (m := 8192) (n := 8) polyMulR13N8A *
        polyOfList (m := 8192) (n := 8) polyMulR13N8B).coeff k =
      (polyOfList (m := 8192) (n := 8) polyMulR13N8Expected).coeff k) ∧
    (∀ k : Fin 8,
      (polyOfList (m := 1024) (n := 8) polyMulR10N8A *
        polyOfList (m := 1024) (n := 8) polyMulR10N8B).coeff k =
      (polyOfList (m := 1024) (n := 8) polyMulR10N8Expected).coeff k) := by
  decide

/-- Single monomial `c * X^d` in `Poly R n`. -/
def monomial {R : Type*} [Zero R] {n : ℕ} (c : R) (d : Fin n) : Poly R n :=
  ⟨fun i => if i = d then c else 0⟩

/-- Coefficient extraction for `monomial c d`. -/
@[simp] theorem monomial_coeff {R : Type*} [Zero R] {n : ℕ} (c : R) (d i : Fin n) :
    (monomial c d).coeff i = if i = d then c else 0 := rfl

/-- Non-wrapping negacyclic product of two monomials (`d₁ + d₂ < n`):
`(a * X^d₁) * (b * X^d₂) = (a * b) * X^(d₁ + d₂)`. -/
theorem monomial_mul_lt {R : Type*} [CommRing R] {n : ℕ}
    (a b : R) (d₁ d₂ : Fin n) (hlt : d₁.val + d₂.val < n) :
    monomial a d₁ * monomial b d₂ = monomial (a * b) ⟨d₁.val + d₂.val, hlt⟩ := by
  ext k
  rw [Poly.mul_coeff, Finset.sum_eq_single d₁]
  · by_cases h1 : d₁.val ≤ k.val
    · rw [dite_eq_left_of_eq_true (eq_true h1)]
      simp only [monomial_coeff, ↓reduceIte]
      by_cases h2 : (⟨k.val - d₁.val, by omega⟩ : Fin n) = d₂
      · have h2v : k.val - d₁.val = d₂.val := Fin.ext_iff.mp h2
        have hk : k = ⟨d₁.val + d₂.val, hlt⟩ := Fin.ext (by dsimp only; omega)
        rw [ite_eq_left_of_eq_true _ _ (eq_true h2), ite_eq_left_of_eq_true _ _ (eq_true hk)]
      · have hk : k ≠ ⟨d₁.val + d₂.val, hlt⟩ := by
          intro heq
          have heqv : k.val = d₁.val + d₂.val := Fin.ext_iff.mp heq
          exact h2 (Fin.ext (by dsimp only; omega))
        simp [h2, hk]
    · rw [dite_eq_right_of_eq_false (eq_false h1)]
      simp only [monomial_coeff, ↓reduceIte]
      have h3 : (⟨n + k.val - d₁.val, by omega⟩ : Fin n) ≠ d₂ := by
        intro heq; have heqv : n + k.val - d₁.val = d₂.val := Fin.ext_iff.mp heq; omega
      have hk : k ≠ ⟨d₁.val + d₂.val, hlt⟩ := by
        intro heq; have heqv : k.val = d₁.val + d₂.val := Fin.ext_iff.mp heq; omega
      simp [h3, hk]
  · intro i _ hi
    simp [monomial_coeff, hi]
  · intro hmem
    exact absurd (Finset.mem_univ d₁) hmem

/-- Wrapping negacyclic product of two monomials (`n ≤ d₁ + d₂`):
`(a * X^d₁) * (b * X^d₂) = -(a * b) * X^(d₁ + d₂ - n)` modulo `X^n + 1`. -/
theorem monomial_mul_ge {R : Type*} [CommRing R] {n : ℕ}
    (a b : R) (d₁ d₂ : Fin n) (hge : n ≤ d₁.val + d₂.val) :
    monomial a d₁ * monomial b d₂ =
      monomial (-(a * b)) ⟨d₁.val + d₂.val - n, by have := d₁.isLt; have := d₂.isLt; omega⟩ := by
  have hd1 := d₁.isLt
  have hd2 := d₂.isLt
  ext k
  rw [Poly.mul_coeff, Finset.sum_eq_single d₁]
  · by_cases h1 : d₁.val ≤ k.val
    · rw [dite_eq_left_of_eq_true (eq_true h1)]
      simp only [monomial_coeff, ↓reduceIte]
      have h2 : (⟨k.val - d₁.val, by omega⟩ : Fin n) ≠ d₂ := by
        intro heq
        have heqv : k.val - d₁.val = d₂.val := Fin.ext_iff.mp heq
        have hk := k.isLt
        omega
      have hk : k ≠ ⟨d₁.val + d₂.val - n, by omega⟩ := by
        intro heq; have heqv : k.val = d₁.val + d₂.val - n := Fin.ext_iff.mp heq; omega
      simp [h2, hk]
    · rw [dite_eq_right_of_eq_false (eq_false h1)]
      simp only [monomial_coeff, ↓reduceIte]
      by_cases h3 : (⟨n + k.val - d₁.val, by omega⟩ : Fin n) = d₂
      · have h3v : n + k.val - d₁.val = d₂.val := Fin.ext_iff.mp h3
        have hk : k = ⟨d₁.val + d₂.val - n, by omega⟩ := Fin.ext (by dsimp only; omega)
        rw [ite_eq_left_of_eq_true _ _ (eq_true h3), ite_eq_left_of_eq_true _ _ (eq_true hk)]
      · have hk : k ≠ ⟨d₁.val + d₂.val - n, by omega⟩ := by
          intro heq
          have heqv : k.val = d₁.val + d₂.val - n := Fin.ext_iff.mp heq
          exact h3 (Fin.ext (by dsimp only; omega))
        simp [h3, hk]
  · intro i _ hi
    simp [monomial_coeff, hi]
  · intro hmem
    exact absurd (Finset.mem_univ d₁) hmem

/-- **Negacyclic wrap-around at full Kopis degree `n = 256`:** `X^200 * X^100 = -X^44` in both
`Poly (ZMod 8192) 256` (`8191 * X^44`) and `Poly (ZMod 1024) 256` (`1023 * X^44`). -/
theorem polyMul_n256_wrap_monomial_matches_rust :
    (monomial (n := 256) (1 : ZMod 8192) ⟨200, by omega⟩ *
        monomial (n := 256) (1 : ZMod 8192) ⟨100, by omega⟩ =
      monomial (n := 256) (8191 : ZMod 8192) ⟨44, by omega⟩) ∧
    (monomial (n := 256) (1 : ZMod 1024) ⟨200, by omega⟩ *
        monomial (n := 256) (1 : ZMod 1024) ⟨100, by omega⟩ =
      monomial (n := 256) (1023 : ZMod 1024) ⟨44, by omega⟩) := by
  constructor
  · rw [monomial_mul_ge (n := 256) _ _ _ _ (by decide)]
    have hcoeff : -((1 : ZMod 8192) * 1) = (8191 : ZMod 8192) := by decide
    rw [hcoeff]; rfl
  · rw [monomial_mul_ge (n := 256) _ _ _ _ (by decide)]
    have hcoeff : -((1 : ZMod 1024) * 1) = (1023 : ZMod 1024) := by decide
    rw [hcoeff]; rfl

/-- **Sparse `n = 256` multi-term negacyclic product in `R₁₃` and `R₁₀`.** Expanding
`(3 X^200 + 5 X^10) * (7 X^100 + 11 X^250)` yields three negacyclic sign flips (degrees `44`,
`194`, `4`) and one non-wrapping term (degree `110`), matching `schoolbook_ring_mul_acc`. -/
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
      monomial (n := 256) (969 : ZMod 1024) ⟨4, by omega⟩) := by
  constructor
  · rw [add_mul, mul_add, mul_add,
      monomial_mul_ge (n := 256) _ _ _ _ (by decide),
      monomial_mul_ge (n := 256) _ _ _ _ (by decide),
      monomial_mul_lt (n := 256) _ _ _ _ (by decide),
      monomial_mul_ge (n := 256) _ _ _ _ (by decide)]
    have hc1 : -((3 : ZMod 8192) * 7) = 8171 := by decide
    have hc2 : -((3 : ZMod 8192) * 11) = 8159 := by decide
    have hc3 : (5 : ZMod 8192) * 7 = 35 := by decide
    have hc4 : -((5 : ZMod 8192) * 11) = 8137 := by decide
    rw [hc1, hc2, hc3, hc4, ← add_assoc]; rfl
  · rw [add_mul, mul_add, mul_add,
      monomial_mul_ge (n := 256) _ _ _ _ (by decide),
      monomial_mul_ge (n := 256) _ _ _ _ (by decide),
      monomial_mul_lt (n := 256) _ _ _ _ (by decide),
      monomial_mul_ge (n := 256) _ _ _ _ (by decide)]
    have hc1 : -((3 : ZMod 1024) * 7) = 1003 := by decide
    have hc2 : -((3 : ZMod 1024) * 11) = 991 := by decide
    have hc3 : (5 : ZMod 1024) * 7 = 35 := by decide
    have hc4 : -((5 : ZMod 1024) * 11) = 969 := by decide
    rw [hc1, hc2, hc3, hc4, ← add_assoc]; rfl

/-! ## Concrete dense Kopis-768-modulus PKE vector (`n = 4, ℓ = 2`) -/

/-- Small-degree (`n = 4, ℓ = 2`) `XiphosParams` sharing Kopis-768's exact moduli
(`q = 8192, p = 1024, T = 16, μ = 8, h₁ = 4, h₂ = 228`) for dense concrete PKE verification. -/
def toyKopis768Params : XiphosParams where
  n := 4
  ℓ := 2
  logQ := 13
  logP := 10
  logT := 4
  μ := 8
  divLen := 11
  skSize := 32
  pkSize := 42
  ctSize := 12
  hn := by omega
  hℓ := by omega
  hlogT_pos := by omega
  hlogT_lt_logP := by omega
  hlogP_lt_logQ := by omega
  hμ_pos := by omega
  hμ_even := ⟨4, rfl⟩
  hdiv8_pk := ⟨10, rfl⟩
  hdiv8_ct := ⟨2, rfl⟩
  hpkSize := rfl
  hctSize := rfl

/-- Concrete `2 × 2` matrix `A` entries over `R₁₃` (`n = 4`) for the dense PKE vector. -/
def toyMatAEntries : List (List (List Nat)) :=
  [[[1234, 5678, 8191, 4096], [2718, 3141, 1618, 6543]],
   [[7777, 1111, 4444, 2222], [5000, 3000, 7000, 1000]]]

/-- Concrete CBD_8-range secret vector `s` (`[1, -2, 3, -1]` and `[-3, 2, 0, 4]` mod `8192`). -/
def toySecSEntries : List (List Nat) :=
  [[1, 8190, 3, 8191], [8189, 2, 0, 4]]

/-- Concrete CBD_8-range ephemeral secret `s'` (`[2, -1, -2, 1]` and `[3, 0, -4, 2]` mod `8192`). -/
def toySecSPrimeEntries : List (List Nat) :=
  [[2, 8191, 8190, 1], [3, 0, 8188, 2]]

/-- Concrete non-zero 4-bit message polynomial `m = 1 + X^2 + X^3`. -/
def toyMsgEntries : List Nat := [1, 0, 1, 1]

/-- Expected `pk.vecB = CompressToR10(Aᵀ * s)` for the dense PKE vector. -/
def toyExpectedVecBEntries : List (List Nat) :=
  [[933, 219, 127, 510], [184, 231, 927, 7]]

/-- Expected `ct.vecBPrime = CompressToR10(A * s')` for the dense PKE vector. -/
def toyExpectedVecBPrimeEntries : List (List Nat) :=
  [[130, 190, 178, 298], [651, 205, 673, 819]]

/-- Expected `ct.cm = CompressToRt(v' - (m << 9))` (`t = 4`) for the dense PKE vector. -/
def toyExpectedCmEntries : List Nat := [9, 4, 3, 5]

/-- Concrete matrix `A` for `toyKopis768Params`. -/
def toyMatA : MatR (ZMod toyKopis768Params.q) toyKopis768Params.n toyKopis768Params.ℓ :=
  fun i j => polyOfList ((toyMatAEntries.getD i.val []).getD j.val [])

/-- Concrete secret vector `s` for `toyKopis768Params`. -/
def toySecS : VecR (ZMod toyKopis768Params.q) toyKopis768Params.n toyKopis768Params.ℓ :=
  fun i => polyOfList (toySecSEntries.getD i.val [])

/-- Concrete ephemeral secret vector `s'` for `toyKopis768Params`. -/
def toySecSPrime : VecR (ZMod toyKopis768Params.q) toyKopis768Params.n toyKopis768Params.ℓ :=
  fun i => polyOfList (toySecSPrimeEntries.getD i.val [])

/-- Concrete message polynomial `m` for `toyKopis768Params`. -/
def toyMsg : Poly2 toyKopis768Params := polyOfList toyMsgEntries

/-- **Concrete dense Kopis-768-modulus PKE differential match and round-trip.** On `toyMatA`,
`toySecS`, `toySecSPrime`, and `toyMsg`, `pkeKeyGenFromSamples` produces `toyExpectedVecBEntries`,
`pkeEncryptFromNonce` produces `toyExpectedVecBPrimeEntries` and `toyExpectedCmEntries`, and
`pkeDecrypt` recovers `toyMsg` bit-for-bit. -/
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
    (∀ k : Fin 4, (pkeDecrypt toyKopis768Params toySecS ct).coeff k = toyMsg.coeff k) := by
  dsimp only
  refine ⟨fun i k => zmod_eq_of_val_eq ?_, fun i k => zmod_eq_of_val_eq ?_,
    fun k => zmod_eq_of_val_eq ?_, fun k => zmod_eq_of_val_eq ?_⟩
  · revert i k; decide
  · revert i k; decide
  · revert k; decide
  · revert k; decide

/-! ## Concrete non-zero `xiphos768Params` PKE and `Bridge` non-vacuity witness -/

/-- Bound on every coefficient of `e * monomial c d` in `PolyZ n` when `|e_j| ≤ B` and `|c| ≤ C`. -/
private theorem abs_mul_monomial_le {n : ℕ} (e : PolyZ n) (c : ℤ) (d : Fin n)
    (B C : ℤ) (he : ∀ j : Fin n, |e.coeff j| ≤ B) (hc : |c| ≤ C) (k : Fin n) :
    |(e * monomial c d).coeff k| ≤ B * C := by
  rw [Poly.mul_comm, Poly.mul_coeff, Finset.sum_eq_single d]
  · simp only [monomial_coeff, ↓reduceIte]
    split_ifs with h
    · rw [abs_mul]
      calc |c| * |e.coeff ⟨k.val - d.val, by omega⟩|
          ≤ C * B := mul_le_mul hc (he _) (abs_nonneg _) (le_trans (abs_nonneg c) hc)
        _ = B * C := mul_comm C B
    · rw [abs_neg, abs_mul]
      calc |c| * |e.coeff ⟨n + k.val - d.val, by omega⟩|
          ≤ C * B := mul_le_mul hc (he _) (abs_nonneg _) (le_trans (abs_nonneg c) hc)
        _ = B * C := mul_comm C B
  · intro i _ hi
    simp [monomial_coeff, hi]
  · intro hmem
    exact absurd (Finset.mem_univ d) hmem

/-- Lifting a monomial `monomial c d` through `Poly.map` maps its coefficient when `φ 0 = 0`. -/
private theorem map_monomial_of_zero {R S : Type*} [Zero R] [Zero S] {n : ℕ}
    (φ : R → S) (h0 : φ 0 = 0) (c : R) (d : Fin n) :
    (monomial c d).map φ = monomial (φ c) d := by
  ext i
  simp only [Poly.map_coeff, monomial_coeff]
  split_ifs <;> simp [h0]

/-- Concrete non-zero diagonal monomial matrix `A` for deployed `xiphos768Params`
(`n = 256, ℓ = 3`). -/
def nzMatA : MatR (ZMod 8192) 256 3 :=
  fun i j =>
    match i.val, j.val with
    | 0, 0 => monomial (137 : ZMod 8192) ⟨10, by omega⟩
    | 1, 1 => monomial (251 : ZMod 8192) ⟨20, by omega⟩
    | 2, 2 => monomial (509 : ZMod 8192) ⟨30, by omega⟩
    | _, _ => 0

/-- Concrete non-zero CBD_8-range secret vector `s` for deployed `xiphos768Params`
(`2 X^5`, `-X^12`, `3 X^250`). -/
def nzSecS : VecR (ZMod 8192) 256 3 :=
  fun i =>
    match i.val with
    | 0 => monomial (2 : ZMod 8192) ⟨5, by omega⟩
    | 1 => monomial (8191 : ZMod 8192) ⟨12, by omega⟩
    | _ => monomial (3 : ZMod 8192) ⟨250, by omega⟩

/-- Concrete non-zero CBD_8-range ephemeral secret `s'` for deployed `xiphos768Params`
(`3 X^253`, `2 X^100`, `-2 X^40`), exercising negacyclic wrap-around with `nzMatA`. -/
def nzSecSPrime : VecR (ZMod 8192) 256 3 :=
  fun i =>
    match i.val with
    | 0 => monomial (3 : ZMod 8192) ⟨253, by omega⟩
    | 1 => monomial (2 : ZMod 8192) ⟨100, by omega⟩
    | _ => monomial (8190 : ZMod 8192) ⟨40, by omega⟩

/-- The concrete witness inputs `nzMatA`, `nzSecS`, `nzSecSPrime`, and `encap0RandomnessByteArr`
are all non-zero. -/
theorem nz_witness_inputs_nonzero :
    nzMatA ≠ (fun _ _ => 0) ∧
    nzSecS ≠ (fun _ => 0) ∧
    nzSecSPrime ≠ (fun _ => 0) ∧
    deserializeElem1 encap0RandomnessByteArr ≠ 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h
    have hc := congrArg (fun M => (M 0 0).coeff ⟨10, by omega⟩) h
    revert hc; decide
  · intro h
    have hc := congrArg (fun v => (v 0).coeff ⟨5, by omega⟩) h
    revert hc; decide
  · intro h
    have hc := congrArg (fun v => (v 0).coeff ⟨253, by omega⟩) h
    revert hc; decide
  · intro h
    have hc := congrArg (fun f => f.coeff ⟨3, by omega⟩) h
    revert hc; decide

/-- Centered integer bound `|centeredVal (nzSecS i) coeff| ≤ 3` at each monomial entry. -/
private theorem nzSecS_centered_abs_le (e : VecR ℤ 256 3)
    (he : ∀ (i : Fin 3) (j : Fin 256), |(e i).coeff j| ≤ 4) (k : Fin 256) :
    |(vecDot e (vecMap centeredVal nzSecS)).coeff k| ≤ 36 := by
  have h0 : centeredVal (0 : ZMod 8192) = 0 := by decide
  have hc0 : |centeredVal (2 : ZMod 8192)| ≤ 3 := by decide
  have hc1 : |centeredVal (8191 : ZMod 8192)| ≤ 3 := by decide
  have hc2 : |centeredVal (3 : ZMod 8192)| ≤ 3 := by decide
  unfold vecDot
  rw [Poly.sum_coeff, Fin.sum_univ_three]
  have ht0 : |(e 0 * vecMap centeredVal nzSecS 0).coeff k| ≤ 12 := by
    have hm : vecMap centeredVal nzSecS 0 = monomial (centeredVal (2 : ZMod 8192)) ⟨5, by omega⟩ :=
      map_monomial_of_zero centeredVal h0 _ _
    rw [hm]
    exact abs_mul_monomial_le (e 0) _ _ 4 3 (he 0) hc0 k
  have ht1 : |(e 1 * vecMap centeredVal nzSecS 1).coeff k| ≤ 12 := by
    have hm : vecMap centeredVal nzSecS 1 =
        monomial (centeredVal (8191 : ZMod 8192)) ⟨12, by omega⟩ :=
      map_monomial_of_zero centeredVal h0 _ _
    rw [hm]
    exact abs_mul_monomial_le (e 1) _ _ 4 3 (he 1) hc1 k
  have ht2 : |(e 2 * vecMap centeredVal nzSecS 2).coeff k| ≤ 12 := by
    have hm : vecMap centeredVal nzSecS 2 =
        monomial (centeredVal (3 : ZMod 8192)) ⟨250, by omega⟩ :=
      map_monomial_of_zero centeredVal h0 _ _
    rw [hm]
    exact abs_mul_monomial_le (e 2) _ _ 4 3 (he 2) hc2 k
  have htri := abs_add_le
    ((e 0 * vecMap centeredVal nzSecS 0).coeff k + (e 1 * vecMap centeredVal nzSecS 1).coeff k)
    ((e 2 * vecMap centeredVal nzSecS 2).coeff k)
  have htri' := abs_add_le
    ((e 0 * vecMap centeredVal nzSecS 0).coeff k)
    ((e 1 * vecMap centeredVal nzSecS 1).coeff k)
  omega

/-- Centered integer bound `|vecDot e (vecMap centeredVal nzSecSPrime)| ≤ 36` when `|e| ≤ 4`. -/
private theorem nzSecSPrime_centered_abs_le (e : VecR ℤ 256 3)
    (he : ∀ (i : Fin 3) (j : Fin 256), |(e i).coeff j| ≤ 4) (k : Fin 256) :
    |(vecDot e (vecMap centeredVal nzSecSPrime)).coeff k| ≤ 36 := by
  have h0 : centeredVal (0 : ZMod 8192) = 0 := by decide
  have hc0 : |centeredVal (3 : ZMod 8192)| ≤ 3 := by decide
  have hc1 : |centeredVal (2 : ZMod 8192)| ≤ 3 := by decide
  have hc2 : |centeredVal (8190 : ZMod 8192)| ≤ 3 := by decide
  unfold vecDot
  rw [Poly.sum_coeff, Fin.sum_univ_three]
  have ht0 : |(e 0 * vecMap centeredVal nzSecSPrime 0).coeff k| ≤ 12 := by
    have hm : vecMap centeredVal nzSecSPrime 0 =
        monomial (centeredVal (3 : ZMod 8192)) ⟨253, by omega⟩ :=
      map_monomial_of_zero centeredVal h0 _ _
    rw [hm]
    exact abs_mul_monomial_le (e 0) _ _ 4 3 (he 0) hc0 k
  have ht1 : |(e 1 * vecMap centeredVal nzSecSPrime 1).coeff k| ≤ 12 := by
    have hm : vecMap centeredVal nzSecSPrime 1 =
        monomial (centeredVal (2 : ZMod 8192)) ⟨100, by omega⟩ :=
      map_monomial_of_zero centeredVal h0 _ _
    rw [hm]
    exact abs_mul_monomial_le (e 1) _ _ 4 3 (he 1) hc1 k
  have ht2 : |(e 2 * vecMap centeredVal nzSecSPrime 2).coeff k| ≤ 12 := by
    have hm : vecMap centeredVal nzSecSPrime 2 =
        monomial (centeredVal (8190 : ZMod 8192)) ⟨40, by omega⟩ :=
      map_monomial_of_zero centeredVal h0 _ _
    rw [hm]
    exact abs_mul_monomial_le (e 2) _ _ 4 3 (he 2) hc2 k
  have htri := abs_add_le
    ((e 0 * vecMap centeredVal nzSecSPrime 0).coeff k +
      (e 1 * vecMap centeredVal nzSecSPrime 1).coeff k)
    ((e 2 * vecMap centeredVal nzSecSPrime 2).coeff k)
  have htri' := abs_add_le
    ((e 0 * vecMap centeredVal nzSecSPrime 0).coeff k)
    ((e 1 * vecMap centeredVal nzSecSPrime 1).coeff k)
  omega

/-- Every coefficient of `pkeNoiseP` for `nzMatA`, `nzSecS`, `nzSecSPrime` and any message `m`
lies strictly inside `[-256, 256)` (in fact `[-41, 41]`), discharging the Xiphos-768 PKE noise
precondition on concrete non-zero secrets. -/
theorem nz_pkeNoiseP_bounds (m : Poly2 xiphos768Params) (k : Fin 256) :
    -(256 : ℤ) ≤ (pkeNoiseP xiphos768Params nzMatA nzSecS nzSecSPrime m).coeff k ∧
      (pkeNoiseP xiphos768Params nzMatA nzSecS nzSecSPrime m).coeff k < (256 : ℤ) := by
  have hinner : |(pkeInnerNoiseQ xiphos768Params nzMatA nzSecS nzSecSPrime).coeff k| ≤ 72 := by
    let eBPrime : VecR ℤ 256 3 := compressToR10ErrVec xiphos768Params (matVecMul nzMatA nzSecSPrime)
    let eB : VecR ℤ 256 3 :=
      compressToR10ErrVec xiphos768Params (matVecMul (matTranspose nzMatA) nzSecS)
    have heq : (pkeInnerNoiseQ xiphos768Params nzMatA nzSecS nzSecSPrime).coeff k =
        (vecDot eBPrime (vecMap centeredVal nzSecS)).coeff k -
          (vecDot eB (vecMap centeredVal nzSecSPrime)).coeff k := rfl
    rw [heq]
    have h1 := nzSecS_centered_abs_le eBPrime
      (fun i j => abs_compressToRpErr_le xiphos768Params _) k
    have h2 := nzSecSPrime_centered_abs_le eB
      (fun i j => abs_compressToRpErr_le xiphos768Params _) k
    have hsub := abs_sub_le
      ((vecDot eBPrime (vecMap centeredVal nzSecS)).coeff k)
      0
      ((vecDot eB (vecMap centeredVal nzSecSPrime)).coeff k)
    simp only [sub_zero, zero_sub, abs_neg] at hsub
    omega
  have hct : |(pkeCiphertextNoiseP xiphos768Params nzMatA nzSecS nzSecSPrime m).coeff k| ≤ 32 :=
    abs_compressToRTErr_le xiphos768Params _
  unfold pkeNoiseP
  dsimp only
  have hq : ((2 ^ xiphos768Params.shiftQP : ℕ) : ℤ) = 8 := rfl
  rw [hq]
  have ⟨hilo, hihi⟩ := abs_le.mp hinner
  have ⟨hclo, hchi⟩ := abs_le.mp hct
  omega

/-- **Concrete non-zero Xiphos-768 PKE round-trip witness.** Over deployed `xiphos768Params`
(`n = 256, ℓ = 3`), `pkeDecrypt` recovers the real 32-byte `encap-0.randomness` message encrypted
under concrete non-zero `nzMatA`, `nzSecS`, and `nzSecSPrime`. -/
theorem xiphos768_nonzero_pke_roundtrip :
    let m := deserializeElem1 encap0RandomnessByteArr
    pkeDecrypt xiphos768Params nzSecS
      (pkeEncryptFromNonce xiphos768Params
        (pkeKeyGenFromSamples xiphos768Params nzMatA nzSecS) m nzSecSPrime) = m :=
  pkeDecrypt_pkeEncrypt_eq_of_noiseP_bounds xiphos768Params nzMatA nzSecS nzSecSPrime
    (deserializeElem1 encap0RandomnessByteArr)
    (nz_pkeNoiseP_bounds (deserializeElem1 encap0RandomnessByteArr))

/-- Concrete non-zero `KopisHashOracles xiphos768Params` bundle pairing `nzMatA`, `nzSecS`, and
`nzSecSPrime` with deterministic byte-level oracles so `kopis768XiphosPrimitives` can be
exercised end-to-end on real `keygen-0` / `encap-0` byte inputs. -/
def nzBridgeOracles : KopisHashOracles xiphos768Params where
  H_kg sk := (keygen0MatSeedByteArr, sk, encap0RandomnessByteArr)
  H_div rho _ := rho
  H_pk _ := keygen0MatSeedByteArr
  H_fo m _ := { kopisSharedSecret := m, pkeRand := encap0RandomnessByteArr }
  H_ct _ := encap0RandomnessByteArr
  H_ss m _ := m
  H_fb z _ := z
  samplers :=
    { genMat := fun _ => nzMatA
      genSecret := fun seed => if seed = keygen0SkByteArr then nzSecS else nzSecSPrime }

/-- **Concrete non-zero `Xiphos.Kopis.Bridge` non-vacuity witness.** Instantiating
`kopis768XiphosPrimitives` with `nzBridgeOracles`, real `keygen-0.sk`, `keygen-0.d`, and
`encap-0.randomness`, honest `XiphosDecap` recovers `some 100000` on the serialized `1088`-byte
ciphertext produced by `XiphosEncap`. -/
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
  · dsimp only
    intro k
    have hne : encap0RandomnessByteArr ≠ keygen0SkByteArr := by
      intro h
      have h0 := congrArg (fun v : ByteArr 32 => v[0]) h
      revert h0; decide
    simpa only [kopis768XiphosPrimitives, kopisXiphosPrimitives, kopisParamPrimitives,
      ParamPrimitives.toPrimitives, XiphosExpandSecretKey, nzBridgeOracles, hne, ↓reduceIte]
      using nz_pkeNoiseP_bounds (deserializeElem1 encap0RandomnessByteArr) k
  · dsimp only
    exact ite_eq_left_of_eq_true _ _ (eq_true rfl)

end Xiphos.Fixtures.RustVectors
