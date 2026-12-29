#!/usr/bin/env python3
"""Bit-exact Rust differential vector checker for Xiphos/Fixtures/RustVectors.lean.

Zero third-party dependencies (Python 3 standard library only).

What this checker verifies:
  1. Independent Python implementation of the exact Rust Kopis reference formulas from
     `vendor/kopis/src/{ser,pke,consts,arithmetic/ntt_arith}.rs`:
       - `CompressToR10` (`compress_to_r10` + 10-bit masking)
       - `CompressToRt` (`compress_to_rt::<4>` and `compress_to_rt::<6>`)
       - `DecodeMsg` (`decode_msg::<4>` with h2 = 228 and `decode_msg::<6>` with h2 = 252)
       - Bit-packing `deserialize_10`/`serialize_10` and `deserialize_generic`/`serialize_generic`
         for widths 10, 4, 6, and 1 (also cross-checking specialized vs generic 10-bit paths)
       - Negacyclic polynomial multiplication in Z_m[X]/(X^n + 1) (`schoolbook_ring_mul_acc`)
       - End-to-end Kopis PKE keygen / encrypt / decrypt (`pke.rs`)
  2. Parses every pinned constant, vector table, byte slice, polynomial literal, and PKE fixture
     in `Xiphos/Fixtures/RustVectors.lean`, verifying exact agreement with the reference formulas
     and zero trust-base regressions (`native_decide`, `sorry`, `axiom`, `maxHeartbeats`).
  3. Cross-checks against `ref/xiphos-zcash-prototype/vectors/xiphos768.json` and
     `ref/xiphos-zcash-prototype/vendor/kopis/src/{consts,pke,ser}.rs` when `ref/` is present:
       - Prints and pins the SHA-256 of `vectors/xiphos768.json`
       - Confirms every pinned byte slice matches the exact offsets in `vectors/xiphos768.json`
       - Round-trips every 992-byte public key and every 1088-byte ciphertext in `xiphos768.json`
       - Cross-checks Rust source constants and formulas in `vendor/kopis/src/`

Environment note (`ref/` excluded from git):
  `ref/` is listed in `.gitignore` and is not checked into the Lean repository. When
  `ref/xiphos-zcash-prototype/vectors/xiphos768.json` is present on disk, this script performs
  the full differential check against the prototype JSON and Rust source files. When `ref/` is
  absent (e.g., in a clean git clone without the reference prototype checkout), the script logs
  that `ref/` is absent and validates complete internal algebraic and bit-packing consistency of
  `Xiphos/Fixtures/RustVectors.lean` against the pinned reference formulas. Pass `--require-ref`
  to fail if `ref/` is missing.
"""

from __future__ import annotations

import argparse
import ast
import hashlib
import json
import re
import sys
from pathlib import Path
from typing import Any


REPO_ROOT = Path(__file__).resolve().parent.parent
LEAN_FILE = REPO_ROOT / "Xiphos" / "Fixtures" / "RustVectors.lean"
REF_ROOT = REPO_ROOT / "ref" / "xiphos-zcash-prototype"
TRACKED_VECTORS_JSON = REPO_ROOT / "vectors" / "xiphos768.json"
VECTORS_JSON = REF_ROOT / "vectors" / "xiphos768.json"
PINNED_VECTORS_SHA256 = "a81e00db0d3b33c5ea32dbc3b1887545ec8dfc0a02e4e164609363363cae87b7"
KOPIS_SRC = REF_ROOT / "vendor" / "kopis" / "src"


# ---------------------------------------------------------------------------
# Reference Rust formulas (vendor/kopis/src/{pke,ser,arithmetic/ntt_arith}.rs)
# ---------------------------------------------------------------------------


def rust_compress_to_r10_coeff(x: int) -> int:
    """vendor/kopis/src/pke.rs:compress_to_r10 + 10-bit serialization mask."""
    return (((x + 4) & 0xFFFF) >> 3) & 0x3FF


def rust_compress_to_rt_coeff(r: int, t: int) -> int:
    """vendor/kopis/src/pke.rs:compress_to_rt + t-bit serialization mask."""
    return (((r + 4) & 0xFFFF) >> (10 - t)) & ((1 << t) - 1)


def rust_decode_msg_coeff(r: int, t: int) -> int:
    """vendor/kopis/src/pke.rs:decode_msg + 1-bit serialization mask."""
    h2 = (1 << 8) - (1 << (10 - t - 1)) + 4
    return (((r + h2) & 0xFFFF) >> 9) & 1


def rust_deserialize_10_group(b: bytes) -> list[int]:
    """vendor/kopis/src/ser.rs:deserialize_10 (one 5-byte group -> four 10-bit coeffs)."""
    assert len(b) == 5
    return [
        b[0] | ((b[1] & 0x03) << 8),
        (b[1] >> 2) | ((b[2] & 0x0F) << 6),
        (b[2] >> 4) | ((b[3] & 0x3F) << 4),
        (b[3] >> 6) | (b[4] << 2),
    ]


def rust_serialize_10_group(d: list[int]) -> bytes:
    """vendor/kopis/src/ser.rs:serialize_10 (four 10-bit coeffs -> one 5-byte group)."""
    assert len(d) == 4
    c = [x & 0x3FF for x in d]
    return bytes(
        [
            c[0] & 0xFF,
            ((c[0] >> 8) | (c[1] << 2)) & 0xFF,
            ((c[1] >> 6) | (c[2] << 4)) & 0xFF,
            ((c[2] >> 4) | (c[3] << 6)) & 0xFF,
            (c[3] >> 2) & 0xFF,
        ]
    )


def rust_deserialize_generic(bs: bytes, n: int, bits: int) -> list[int]:
    """vendor/kopis/src/ser.rs:deserialize_generic::<N, BITS_PER_ELEM>."""
    assert (bits * n) % 8 == 0
    assert len(bs) == bits * n // 8
    out = [0] * n
    bitmask = (1 << bits) - 1
    window = 0
    bits_in_window = 0
    byte_pos = 0
    for idx in range(n):
        while bits_in_window < bits:
            window |= bs[byte_pos] << bits_in_window
            byte_pos += 1
            bits_in_window += 8
        out[idx] = window & bitmask
        window >>= bits
        bits_in_window -= bits
    return out


def rust_serialize_generic(data: list[int], bits: int) -> bytes:
    """vendor/kopis/src/ser.rs:serialize_generic::<BITS_PER_ELEM>."""
    assert (bits * len(data)) % 8 == 0
    out = bytearray(bits * len(data) // 8)
    bitmask = (1 << bits) - 1
    window = 0
    bits_in_window = 0
    byte_pos = 0
    for elem in data:
        window |= (elem & bitmask) << bits_in_window
        bits_in_window += bits
        while bits_in_window >= 8:
            out[byte_pos] = window & 0xFF
            window >>= 8
            bits_in_window -= 8
            byte_pos += 1
    assert bits_in_window == 0
    return bytes(out)


def rust_deserialize_10_elem(bs: bytes) -> list[int]:
    """Full 320-byte -> 256-coeff deserialize_10, cross-checked against deserialize_generic."""
    assert len(bs) == 320
    fast: list[int] = []
    for g in range(64):
        fast.extend(rust_deserialize_10_group(bs[5 * g : 5 * g + 5]))
    generic = rust_deserialize_generic(bs, 256, 10)
    assert fast == generic, "deserialize_10 drifted from deserialize_generic::<256, 10>"
    return fast


def rust_serialize_10_elem(coeffs: list[int]) -> bytes:
    """Full 256-coeff -> 320-byte serialize_10, cross-checked against serialize_generic."""
    assert len(coeffs) == 256
    fast = bytearray()
    for g in range(64):
        fast.extend(rust_serialize_10_group(coeffs[4 * g : 4 * g + 4]))
    generic = rust_serialize_generic(coeffs, 10)
    assert bytes(fast) == generic, "serialize_10 drifted from serialize_generic::<10>"
    return bytes(fast)


def rust_poly_mul(a: list[int], b: list[int], mod: int) -> list[int]:
    """vendor/kopis/src/arithmetic/ntt_arith.rs:schoolbook_ring_mul_acc in Z_mod[X]/(X^n+1)."""
    n = len(a)
    assert len(b) == n
    acc = [0] * n
    for i in range(n):
        for j in range(n):
            prod = (a[i] * b[j]) % mod
            idx = i + j
            if idx < n:
                acc[idx] = (acc[idx] + prod) % mod
            else:
                acc[idx - n] = (acc[idx - n] - prod) % mod
    return acc


def rust_mat_vec_mul(
    mat_a: list[list[list[int]]], vec: list[list[int]], mod: int, transpose: bool = False
) -> list[list[int]]:
    ell = len(mat_a)
    n = len(mat_a[0][0])
    out: list[list[int]] = []
    for i in range(ell):
        acc = [0] * n
        for j in range(ell):
            entry = mat_a[j][i] if transpose else mat_a[i][j]
            prod = rust_poly_mul(entry, vec[j], mod)
            acc = [(x + y) % mod for x, y in zip(acc, prod)]
        out.append(acc)
    return out


def rust_vec_dot(u: list[list[int]], v: list[list[int]], mod: int) -> list[int]:
    n = len(u[0])
    acc = [0] * n
    for ui, vi in zip(u, v):
        prod = rust_poly_mul(ui, vi, mod)
        acc = [(x + y) % mod for x, y in zip(acc, prod)]
    return acc


def rust_pke_roundtrip(
    mat_a: list[list[list[int]]],
    s: list[list[int]],
    s_prime: list[list[int]],
    msg: list[int],
    t: int = 4,
) -> tuple[list[list[int]], list[list[int]], list[int], list[int]]:
    """Exact Kopis PKE keygen / encrypt / decrypt matching vendor/kopis/src/pke.rs."""
    at_s = rust_mat_vec_mul(mat_a, s, 8192, transpose=True)
    vec_b = [[rust_compress_to_r10_coeff(c) for c in poly] for poly in at_s]
    a_sp = rust_mat_vec_mul(mat_a, s_prime, 8192, transpose=False)
    vec_b_prime = [[rust_compress_to_r10_coeff(c) for c in poly] for poly in a_sp]
    s_10 = [[c % 1024 for c in poly] for poly in s]
    sp_10 = [[c % 1024 for c in poly] for poly in s_prime]
    v_prime = rust_vec_dot(vec_b, sp_10, 1024)
    enc_msg = [(b << 9) % 1024 for b in msg]
    cm = [rust_compress_to_rt_coeff((vp - em) % 1024, t) for vp, em in zip(v_prime, enc_msg)]
    v = rust_vec_dot(vec_b_prime, s_10, 1024)
    cm10 = [(c << (10 - t)) % 1024 for c in cm]
    dec = [rust_decode_msg_coeff((vi - ci) % 1024, t) for vi, ci in zip(v, cm10)]
    return vec_b, vec_b_prime, cm, dec


# ---------------------------------------------------------------------------
# Lean source parser for Xiphos/Fixtures/RustVectors.lean
# ---------------------------------------------------------------------------


def extract_lean_def_expr(lean_text: str, name: str) -> str:
    """Extract the RHS expression of a top-level `def <name> : ... := <expr>`."""
    pattern = re.compile(rf"^def\s+{re.escape(name)}\b[^:=]*:[^:=]*:=\s*", re.MULTILINE)
    m = pattern.search(lean_text)
    if not m:
        raise ValueError(f"Could not locate `def {name}` in {LEAN_FILE}")
    start = m.end()
    # Read until the next top-level blank line followed by a doc comment/decl or EOF.
    rest = lean_text[start:]
    # Strip leading whitespace
    i = 0
    while i < len(rest) and rest[i] in " \t\r\n":
        i += 1
    if rest[i] == '"':
        end = rest.index('"', i + 1)
        return rest[i : end + 1]
    if rest[i] in "[({":
        open_ch = rest[i]
        close_ch = {"[": "]", "(": ")", "{": "}"}[open_ch]
        depth = 0
        in_str = False
        j = i
        while j < len(rest):
            ch = rest[j]
            if ch == '"' and (j == 0 or rest[j - 1] != "\\"):
                in_str = not in_str
            elif not in_str:
                if ch == open_ch:
                    depth += 1
                elif ch == close_ch:
                    depth -= 1
                    if depth == 0:
                        return rest[i : j + 1]
            j += 1
        raise ValueError(f"Unbalanced delimiter in `def {name}`")
    raise ValueError(f"Unexpected expression start {rest[i:i+20]!r} in `def {name}`")


def parse_lean_literal(expr: str) -> Any:
    """Parse a Lean list/tuple/string/int literal via Python's ast.literal_eval."""
    return ast.literal_eval(expr)


def parse_slice_bytes_in_def(lean_text: str, def_name: str) -> list[bytes]:
    """Extract all inline `[0x.., ...]` byte-list literals inside a given Lean definition."""
    pat = re.compile(rf"^def\s+{re.escape(def_name)}\b.*?(?=\n(?:/--|\n/-!|theorem\s|def\s|private\s))", re.MULTILINE | re.DOTALL)
    m = pat.search(lean_text)
    if not m:
        raise ValueError(f"Could not locate body of `def {def_name}`")
    body = m.group(0)
    matches = re.findall(r"\[(0x[0-9a-fA-F]{2}(?:\s*,\s*0x[0-9a-fA-F]{2})+)\]", body)
    return [bytes(ast.literal_eval(f"[{raw}]")) for raw in matches]


def parse_slice_nats_in_def(lean_text: str, def_name: str) -> list[list[int]]:
    """Extract all inline `[n1, n2, ...]` nat-list literals inside a given Lean definition."""
    pat = re.compile(rf"^def\s+{re.escape(def_name)}\b.*?(?=\n(?:/--|\n/-!|theorem\s|def\s|private\s))", re.MULTILINE | re.DOTALL)
    m = pat.search(lean_text)
    if not m:
        raise ValueError(f"Could not locate body of `def {def_name}`")
    body = m.group(0)
    matches = re.findall(r"\[(\d+(?:\s*,\s*\d+)+)\]", body)
    return [ast.literal_eval(f"[{raw}]") for raw in matches]


# ---------------------------------------------------------------------------
# Verification passes
# ---------------------------------------------------------------------------


def strip_lean_comments(text: str) -> str:
    """Strip `--` line comments and nested `/- ... -/` block comments from Lean source."""
    out: list[str] = []
    i = 0
    depth = 0
    n = len(text)
    while i < n:
        if depth == 0 and text.startswith("--", i):
            j = text.find("\n", i)
            i = n if j < 0 else j
        elif text.startswith("/-", i):
            depth += 1
            i += 2
        elif depth > 0 and text.startswith("-/", i):
            depth -= 1
            i += 2
        elif depth > 0:
            i += 1
        else:
            out.append(text[i])
            i += 1
    return "".join(out)


def check_trust_hygiene(lean_text: str, errors: list[str]) -> None:
    code = strip_lean_comments(lean_text)
    for forbidden in ("native_decide", "sorry", "maxHeartbeats", "@[csimp]", "import Mathlib\n", "import Mathlib.Tactic"):
        if forbidden in code:
            errors.append(f"Trust-hygiene violation in {LEAN_FILE.name}: found `{forbidden.strip()}`")
    if re.search(r"^\s*axiom\b", code, re.MULTILINE):
        errors.append(f"Trust-hygiene violation in {LEAN_FILE.name}: found `axiom` declaration")
    if re.search(r"set_option\s+linter\.", code):
        errors.append(f"Trust-hygiene violation in {LEAN_FILE.name}: found `set_option linter.*`")


def check_algebraic_vectors(lean_text: str, errors: list[str]) -> dict[str, Any]:
    """Parse and verify every pinned vector in RustVectors.lean against Rust formulas."""
    parsed: dict[str, Any] = {}

    parsed["sha256"] = parse_lean_literal(extract_lean_def_expr(lean_text, "xiphos768VectorsSha256"))
    parsed["keygen0_sk"] = bytes(parse_lean_literal(extract_lean_def_expr(lean_text, "keygen0SkBytes")))
    parsed["keygen0_d"] = bytes(parse_lean_literal(extract_lean_def_expr(lean_text, "keygen0DivBytes")))
    parsed["keygen0_mat_seed"] = bytes(parse_lean_literal(extract_lean_def_expr(lean_text, "keygen0MatSeedBytes")))
    parsed["encap0_rand"] = bytes(parse_lean_literal(extract_lean_def_expr(lean_text, "encap0RandomnessBytes")))

    # 1. CompressToR10
    r10_vecs = parse_lean_literal(extract_lean_def_expr(lean_text, "compressToR10Vectors"))
    if len(r10_vecs) < 10:
        errors.append(f"compressToR10Vectors unexpectedly short ({len(r10_vecs)})")
    for x, expected in r10_vecs:
        got = rust_compress_to_r10_coeff(x)
        if got != expected:
            errors.append(f"CompressToR10({x}): Lean pins {expected}, Rust gives {got}")

    # 2. CompressToRt (t=4 and t=6)
    rt768_vecs = parse_lean_literal(extract_lean_def_expr(lean_text, "compressToRT768Vectors"))
    for x, expected in rt768_vecs:
        got = rust_compress_to_rt_coeff(x, 4)
        if got != expected:
            errors.append(f"CompressToRt<4>({x}): Lean pins {expected}, Rust gives {got}")

    rt1024_vecs = parse_lean_literal(extract_lean_def_expr(lean_text, "compressToRT1024Vectors"))
    for x, expected in rt1024_vecs:
        got = rust_compress_to_rt_coeff(x, 6)
        if got != expected:
            errors.append(f"CompressToRt<6>({x}): Lean pins {expected}, Rust gives {got}")

    # 3. DecodeMsg (t=4 h2=228 and t=6 h2=252)
    dec768_vecs = parse_lean_literal(extract_lean_def_expr(lean_text, "decodeMsg768Vectors"))
    for x, expected in dec768_vecs:
        got = rust_decode_msg_coeff(x, 4)
        if got != expected:
            errors.append(f"DecodeMsg<4>({x}): Lean pins {expected}, Rust gives {got}")

    dec1024_vecs = parse_lean_literal(extract_lean_def_expr(lean_text, "decodeMsg1024Vectors"))
    for x, expected in dec1024_vecs:
        got = rust_decode_msg_coeff(x, 6)
        if got != expected:
            errors.append(f"DecodeMsg<6>({x}): Lean pins {expected}, Rust gives {got}")

    # 4a. 10-bit packing groups + prefix tiling + pk splice
    pack10_vecs = parse_lean_literal(extract_lean_def_expr(lean_text, "pack10GroupVectors"))
    parsed["pack10_groups"] = {}
    for label, bs_list, coeffs in pack10_vecs:
        bs = bytes(bs_list)
        parsed["pack10_groups"][label] = (bs, coeffs)
        got_fast = rust_deserialize_10_group(bs)
        got_gen = rust_deserialize_generic(bs, 4, 10)
        if got_fast != coeffs or got_gen != coeffs:
            errors.append(f"pack10Group({label}): Lean pins {coeffs}, Rust gives fast={got_fast}, gen={got_gen}")
        repacked = rust_serialize_10_group(coeffs)
        repacked_gen = rust_serialize_generic(coeffs, 10)
        if repacked != bs or repacked_gen != bs:
            errors.append(f"serialize_10({label}): repacked {repacked.hex()} != {bs.hex()}")

    kg0_pref_bs = bytes(parse_lean_literal(extract_lean_def_expr(lean_text, "keygen0PkPrefix10Bytes")))
    kg0_pref_cs = parse_lean_literal(extract_lean_def_expr(lean_text, "keygen0PkPrefix8Coeffs"))
    parsed["keygen0_pk_prefix10"] = kg0_pref_bs
    if rust_deserialize_generic(kg0_pref_bs, 8, 10) != kg0_pref_cs:
        errors.append("keygen0PkPrefix10Bytes / keygen0PkPrefix8Coeffs mismatch")
    if rust_serialize_generic(kg0_pref_cs, 10) != kg0_pref_bs:
        errors.append("keygen0PkPrefix8Coeffs re-serialization mismatch")
    # Also check inline slices inside keygen0PkSpliceBytes match pack10GroupVectors
    kg0_splice_inline = parse_slice_bytes_in_def(lean_text, "keygen0PkSpliceBytes")
    expected_kg0_inline = [
        parsed["pack10_groups"]["keygen-0.pk[320..325]"][0],
        parsed["pack10_groups"]["keygen-0.pk[640..645]"][0],
        parsed["pack10_groups"]["keygen-0.pk[955..960]"][0],
    ]
    if kg0_splice_inline != expected_kg0_inline:
        errors.append(f"keygen0PkSpliceBytes inline slices drifted: {kg0_splice_inline} != {expected_kg0_inline}")

    # 4b. 4-bit packing slices + periodic tiling + ct splice
    elem4_vecs = parse_lean_literal(extract_lean_def_expr(lean_text, "elem4SliceVectors"))
    parsed["elem4_slices"] = {}
    for label, bs_list, coeffs in elem4_vecs:
        bs = bytes(bs_list)
        parsed["elem4_slices"][label] = (bs, coeffs)
        got = rust_deserialize_generic(bs, len(bs) * 2, 4)
        if got != coeffs:
            errors.append(f"elem4({label}): Lean pins {coeffs}, Rust gives {got}")
        if rust_serialize_generic(coeffs, 4) != bs:
            errors.append(f"serialize_4({label}): round-trip mismatch")

    cm_per_bs = parse_slice_bytes_in_def(lean_text, "encap0CmPeriodicBytes")
    cm_per_cs = parse_slice_nats_in_def(lean_text, "encap0CmPeriodicPoly")
    if cm_per_bs != [parsed["elem4_slices"]["encap-0.ct[960..968]"][0]]:
        errors.append("encap0CmPeriodicBytes drifted from encap-0.ct[960..968]")
    if cm_per_cs != [parsed["elem4_slices"]["encap-0.ct[960..968]"][1]]:
        errors.append("encap0CmPeriodicPoly drifted from encap-0.ct[960..968]")

    ct_splice_inline = parse_slice_bytes_in_def(lean_text, "encap0CtSpliceBytes")
    expected_ct_inline = [
        parsed["pack10_groups"]["encap-0.ct[0..5]"][0],
        parsed["pack10_groups"]["encap-0.ct[320..325]"][0],
        parsed["pack10_groups"]["encap-0.ct[640..645]"][0],
        parsed["elem4_slices"]["encap-0.ct[960..968]"][0],
        parsed["elem4_slices"]["encap-0.ct[1080..1088]"][0],
    ]
    if ct_splice_inline != expected_ct_inline:
        errors.append("encap0CtSpliceBytes inline slices drifted from encap-0.ct")

    # 4c. 6-bit packing groups + periodic tiling
    pack6_vecs = parse_lean_literal(extract_lean_def_expr(lean_text, "pack6GroupVectors"))
    parsed["pack6_groups"] = {}
    for label, bs_list, coeffs in pack6_vecs:
        bs = bytes(bs_list)
        parsed["pack6_groups"][label] = (bs, coeffs)
        got = rust_deserialize_generic(bs, 4, 6)
        if got != coeffs:
            errors.append(f"pack6Group({label}): Lean pins {coeffs}, Rust gives {got}")
        if rust_serialize_generic(coeffs, 6) != bs:
            errors.append(f"serialize_6({label}): round-trip mismatch")

    e6_per_bs = parse_slice_bytes_in_def(lean_text, "elem6PeriodicBytes")
    e6_per_cs = parse_slice_nats_in_def(lean_text, "elem6PeriodicPoly")
    e6_expected_bs = (
        parsed["pack6_groups"]["encap-0.ct[960..963]"][0]
        + parsed["pack6_groups"]["encap-0.ct[963..966]"][0]
    )
    e6_expected_cs = (
        parsed["pack6_groups"]["encap-0.ct[960..963]"][1]
        + parsed["pack6_groups"]["encap-0.ct[963..966]"][1]
    )
    if e6_per_bs != [e6_expected_bs] or e6_per_cs != [e6_expected_cs]:
        errors.append("elem6PeriodicBytes / elem6PeriodicPoly drifted from pack6GroupVectors")

    # 4d. 1-bit packing on encap-0.randomness
    rand_bits = rust_deserialize_generic(parsed["encap0_rand"], 256, 1)
    if rust_serialize_generic(rand_bits, 1) != parsed["encap0_rand"]:
        errors.append("encap-0.randomness 1-bit round-trip failed")
    first32 = parse_lean_literal(extract_lean_def_expr(lean_text, "encap0RandFirst32Bits"))
    last16 = parse_lean_literal(extract_lean_def_expr(lean_text, "encap0RandLast16Bits"))
    if rand_bits[:32] != first32:
        errors.append(f"encap0RandFirst32Bits mismatch: Lean={first32}, Rust={rand_bits[:32]}")
    if rand_bits[240:] != last16:
        errors.append(f"encap0RandLast16Bits mismatch: Lean={last16}, Rust={rand_bits[240:]}")

    # 5. Negacyclic polynomial multiplication (dense n=4, n=8, and sparse n=256)
    for prefix, mod in [
        ("polyMulR13N4", 8192),
        ("polyMulR10N4", 1024),
        ("polyMulR13N8", 8192),
        ("polyMulR10N8", 1024),
    ]:
        a = parse_lean_literal(extract_lean_def_expr(lean_text, f"{prefix}A"))
        b = parse_lean_literal(extract_lean_def_expr(lean_text, f"{prefix}B"))
        exp = parse_lean_literal(extract_lean_def_expr(lean_text, f"{prefix}Expected"))
        got = rust_poly_mul(a, b, mod)
        if got != exp:
            errors.append(f"{prefix} (mod {mod}): Lean pins {exp}, Rust gives {got}")

    # Sparse n=256 wrap-around verification (X^200 * X^100 and (3 X^200 + 5 X^10)*(7 X^100 + 11 X^250))
    for mod, wrap_c, sparse_expected in [
        (8192, 8191, {44: 8171, 194: 8159, 110: 35, 4: 8137}),
        (1024, 1023, {44: 1003, 194: 991, 110: 35, 4: 969}),
    ]:
        p1 = [0] * 256
        p2 = [0] * 256
        p1[200] = 1
        p2[100] = 1
        prod = rust_poly_mul(p1, p2, mod)
        if prod[44] != wrap_c or any(prod[k] != 0 for k in range(256) if k != 44):
            errors.append(f"n=256 wrap monomial X^200*X^100 mod {mod} failed")

        s1 = [0] * 256
        s2 = [0] * 256
        s1[200], s1[10] = 3, 5
        s2[100], s2[250] = 7, 11
        sprod = rust_poly_mul(s1, s2, mod)
        for deg in range(256):
            exp_val = sparse_expected.get(deg, 0)
            if sprod[deg] != exp_val:
                errors.append(f"n=256 sparse mul mod {mod} deg {deg}: got {sprod[deg]}, expected {exp_val}")
        for deg, exp_val in sparse_expected.items():
            needle = f"monomial (n := 256) ({exp_val} : ZMod {mod}) ⟨{deg}, by omega⟩"
            if needle not in lean_text:
                errors.append(f"Missing pinned sparse n=256 term in Lean: `{needle}`")

    # 6. Concrete dense Kopis-768-modulus PKE (n=4, ell=2)
    toy_a = parse_lean_literal(extract_lean_def_expr(lean_text, "toyMatAEntries"))
    toy_s = parse_lean_literal(extract_lean_def_expr(lean_text, "toySecSEntries"))
    toy_sp = parse_lean_literal(extract_lean_def_expr(lean_text, "toySecSPrimeEntries"))
    toy_m = parse_lean_literal(extract_lean_def_expr(lean_text, "toyMsgEntries"))
    toy_exp_b = parse_lean_literal(extract_lean_def_expr(lean_text, "toyExpectedVecBEntries"))
    toy_exp_bp = parse_lean_literal(extract_lean_def_expr(lean_text, "toyExpectedVecBPrimeEntries"))
    toy_exp_cm = parse_lean_literal(extract_lean_def_expr(lean_text, "toyExpectedCmEntries"))
    got_b, got_bp, got_cm, got_dec = rust_pke_roundtrip(toy_a, toy_s, toy_sp, toy_m, t=4)
    if got_b != toy_exp_b:
        errors.append(f"toyPke vecB: Lean pins {toy_exp_b}, Rust gives {got_b}")
    if got_bp != toy_exp_bp:
        errors.append(f"toyPke vecBPrime: Lean pins {toy_exp_bp}, Rust gives {got_bp}")
    if got_cm != toy_exp_cm:
        errors.append(f"toyPke cm: Lean pins {toy_exp_cm}, Rust gives {got_cm}")
    if got_dec != toy_m:
        errors.append(f"toyPke decrypt failed: got {got_dec}, expected {toy_m}")

    # 7. Concrete non-zero xiphos768Params (n=256, ell=3) PKE round-trip check
    nz_a = [[[0] * 256 for _ in range(3)] for _ in range(3)]
    nz_a[0][0][10] = 137
    nz_a[1][1][20] = 251
    nz_a[2][2][30] = 509
    nz_s = [[0] * 256 for _ in range(3)]
    nz_s[0][5] = 2
    nz_s[1][12] = 8191
    nz_s[2][250] = 3
    nz_sp = [[0] * 256 for _ in range(3)]
    nz_sp[0][253] = 3
    nz_sp[1][100] = 2
    nz_sp[2][40] = 8190
    _, _, _, nz_dec = rust_pke_roundtrip(nz_a, nz_s, nz_sp, rand_bits, t=4)
    if nz_dec != rand_bits:
        errors.append("xiphos768 non-zero witness PKE round-trip failed in Python reference")

    return parsed


def check_against_ref(
    parsed: dict[str, Any], errors: list[str], vectors_json: Path = VECTORS_JSON
) -> tuple[str, int, int]:
    """Cross-check pinned slices against vectors/xiphos768.json and vendor/kopis/src/."""
    raw = vectors_json.read_bytes()
    actual_sha = hashlib.sha256(raw).hexdigest()
    if actual_sha != PINNED_VECTORS_SHA256:
        errors.append(
            f"vectors/xiphos768.json SHA-256 mismatch against pinned script digest: "
            f"expected {PINNED_VECTORS_SHA256}, disk has {actual_sha}"
        )
    if actual_sha != parsed["sha256"]:
        errors.append(
            f"vectors/xiphos768.json SHA-256 drift: Lean pins {parsed['sha256']}, disk has {actual_sha}"
        )
    if actual_sha != PINNED_VECTORS_SHA256 or actual_sha != parsed["sha256"]:
        return actual_sha, 0, 0

    data = json.loads(raw)
    keygen_by_id = {entry["id"]: entry for entry in data["keygen"]}
    encap_by_id = {entry["id"]: entry for entry in data["encap"]}

    kg0 = keygen_by_id["keygen-0"]
    kg0_pk = bytes.fromhex(kg0["pk"])
    enc0 = encap_by_id["encap-0"]
    enc0_ct = bytes.fromhex(enc0["ct"])
    enc3 = encap_by_id["encap-3"]
    enc3_pk = bytes.fromhex(enc3["pk"])
    enc3_ct = bytes.fromhex(enc3["ct"])

    slice_checks = [
        ("keygen-0.sk", parsed["keygen0_sk"], bytes.fromhex(kg0["sk"])),
        ("keygen-0.d", parsed["keygen0_d"], bytes.fromhex(kg0["d"])),
        ("keygen-0.pk[0..10]", parsed["keygen0_pk_prefix10"], kg0_pk[0:10]),
        ("keygen-0.pk[960..992]", parsed["keygen0_mat_seed"], kg0_pk[960:992]),
        ("encap-0.randomness", parsed["encap0_rand"], bytes.fromhex(enc0["randomness"])),
        ("keygen-0.pk[0..5]", parsed["pack10_groups"]["keygen-0.pk[0..5]"][0], kg0_pk[0:5]),
        ("keygen-0.pk[5..10]", parsed["pack10_groups"]["keygen-0.pk[5..10]"][0], kg0_pk[5:10]),
        ("keygen-0.pk[320..325]", parsed["pack10_groups"]["keygen-0.pk[320..325]"][0], kg0_pk[320:325]),
        ("keygen-0.pk[640..645]", parsed["pack10_groups"]["keygen-0.pk[640..645]"][0], kg0_pk[640:645]),
        ("keygen-0.pk[955..960]", parsed["pack10_groups"]["keygen-0.pk[955..960]"][0], kg0_pk[955:960]),
        ("encap-0.ct[0..5]", parsed["pack10_groups"]["encap-0.ct[0..5]"][0], enc0_ct[0:5]),
        ("encap-0.ct[320..325]", parsed["pack10_groups"]["encap-0.ct[320..325]"][0], enc0_ct[320:325]),
        ("encap-0.ct[640..645]", parsed["pack10_groups"]["encap-0.ct[640..645]"][0], enc0_ct[640:645]),
        ("encap-3.ct[0..5]", parsed["pack10_groups"]["encap-3.ct[0..5]"][0], enc3_ct[0:5]),
        ("encap-3.pk[0..5]", parsed["pack10_groups"]["encap-3.pk[0..5]"][0], enc3_pk[0:5]),
        ("encap-3.pk (all 992 bytes == 0xff)", b"\xff" * 992, enc3_pk),
        ("encap-0.ct[960..968]", parsed["elem4_slices"]["encap-0.ct[960..968]"][0], enc0_ct[960:968]),
        ("encap-0.ct[1080..1088]", parsed["elem4_slices"]["encap-0.ct[1080..1088]"][0], enc0_ct[1080:1088]),
        ("encap-3.ct[960..968]", parsed["elem4_slices"]["encap-3.ct[960..968]"][0], enc3_ct[960:968]),
        ("encap-3.ct[1080..1088]", parsed["elem4_slices"]["encap-3.ct[1080..1088]"][0], enc3_ct[1080:1088]),
        ("encap-0.ct[960..963]", parsed["pack6_groups"]["encap-0.ct[960..963]"][0], enc0_ct[960:963]),
        ("encap-0.ct[963..966]", parsed["pack6_groups"]["encap-0.ct[963..966]"][0], enc0_ct[963:966]),
    ]
    for label, lean_bs, json_bs in slice_checks:
        if lean_bs != json_bs:
            errors.append(f"Slice drift for {label}: Lean={lean_bs.hex()}, JSON={json_bs.hex()}")

    # Full-file codec round-trip over every pk (992 bytes) and ct (1088 bytes) in xiphos768.json.
    pk_count = 0
    for group in (data["keygen"], data["encap"]):
        for entry in group:
            pk = bytes.fromhex(entry["pk"])
            if len(pk) != 992:
                errors.append(f"{entry['id']}: pk length {len(pk)} != 992")
                continue
            rebuilt = bytearray()
            for ell in range(3):
                coeffs = rust_deserialize_10_elem(pk[ell * 320 : (ell + 1) * 320])
                rebuilt.extend(rust_serialize_10_elem(coeffs))
            rebuilt.extend(pk[960:992])
            if bytes(rebuilt) != pk:
                errors.append(f"{entry['id']}: full 992-byte pk round-trip failed")
            pk_count += 1

    ct_count = 0
    for group in (data["encap"], data["decap"]):
        for entry in group:
            ct = bytes.fromhex(entry["ct"])
            if len(ct) != 1088:
                errors.append(f"{entry['id']}: ct length {len(ct)} != 1088")
                continue
            rebuilt = bytearray()
            for ell in range(3):
                coeffs = rust_deserialize_10_elem(ct[ell * 320 : (ell + 1) * 320])
                rebuilt.extend(rust_serialize_10_elem(coeffs))
            cm_coeffs = rust_deserialize_generic(ct[960:1088], 256, 4)
            rebuilt.extend(rust_serialize_generic(cm_coeffs, 4))
            if bytes(rebuilt) != ct:
                errors.append(f"{entry['id']}: full 1088-byte ct round-trip failed")
            ct_count += 1

    # Cross-check vendor/kopis/src/{consts,pke,ser}.rs anchors when present.
    consts_rs = KOPIS_SRC / "consts.rs"
    pke_rs = KOPIS_SRC / "pke.rs"
    ser_rs = KOPIS_SRC / "ser.rs"
    if consts_rs.exists() and pke_rs.exists() and ser_rs.exists():
        consts_txt = consts_rs.read_text()
        pke_txt = pke_rs.read_text()
        ser_txt = ser_rs.read_text()
        expected_rust_snippets = [
            (consts_rs.name, consts_txt, "const RING_DEG: usize = 256;"),
            (consts_rs.name, consts_txt, "const KOPIS768_L: usize = 3;"),
            (consts_rs.name, consts_txt, "const KOPIS768_T: usize = 4;"),
            (consts_rs.name, consts_txt, "const KOPIS768_MU: usize = 8;"),
            (consts_rs.name, consts_txt, "const KOPIS1024_L: usize = 4;"),
            (consts_rs.name, consts_txt, "const KOPIS1024_T: usize = 6;"),
            (consts_rs.name, consts_txt, "const KOPIS1024_MU: usize = 6;"),
            (pke_rs.name, pke_txt, "v.wrapping_add_to_all(4);"),
            (pke_rs.name, pke_txt, "v.shift_right(3);"),
            (pke_rs.name, pke_txt, "r.shift_right(10 - T);"),
            (pke_rs.name, pke_txt, "let h2 = (1 << 8) - (1 << (10 - T - 1)) + 4;"),
            (pke_rs.name, pke_txt, "r.shift_right(9);"),
            (ser_rs.name, ser_txt, "out[o] = w(0) | ((w(1) & 0x03) << 8);"),
            (ser_rs.name, ser_txt, "out[o + 3] = (w(3) >> 6) | (w(4) << 2);"),
        ]
        for fname, content, snippet in expected_rust_snippets:
            if snippet not in content:
                errors.append(f"Rust source drift in {fname}: expected `{snippet}`")

    return actual_sha, pk_count, ct_count


def main() -> int:
    parser = argparse.ArgumentParser(
        description="Verify Xiphos/Fixtures/RustVectors.lean against Kopis Rust formulas and vectors/xiphos768.json."
    )
    parser.add_argument(
        "--require-ref",
        action="store_true",
        help="Exit non-zero if the external reference vectors JSON file is absent.",
    )
    parser.add_argument(
        "--vectors-json",
        type=Path,
        default=VECTORS_JSON,
        help="Path to xiphos768.json (defaults to ref/xiphos-zcash-prototype/vectors/xiphos768.json).",
    )
    args = parser.parse_args()
    vectors_json: Path = args.vectors_json

    if not LEAN_FILE.exists():
        print(f"ERROR: Lean vector module not found: {LEAN_FILE}", file=sys.stderr)
        return 1

    lean_text = LEAN_FILE.read_text()
    errors: list[str] = []

    check_trust_hygiene(lean_text, errors)
    parsed = check_algebraic_vectors(lean_text, errors)

    if vectors_json.exists():
        actual_sha, pk_count, ct_count = check_against_ref(parsed, errors, vectors_json)
        rust_checked = (
            "and checked vendor/kopis/src/{consts,pke,ser}.rs"
            if all((KOPIS_SRC / f).exists() for f in ("consts.rs", "pke.rs", "ser.rs"))
            else "(vendor/kopis/src/ absent; Rust source anchors NOT checked)"
        )
        ref_status = (
            f"EXTERNAL-REF VERIFIED: {vectors_json} "
            f"(SHA-256 {actual_sha}), round-tripped {pk_count} pks (992 B) and {ct_count} cts (1088 B) "
            f"{rust_checked}"
        )
    else:
        if args.require_ref:
            errors.append(f"--require-ref set, but {vectors_json} is absent")
        ref_status = (
            f"SELF-CHECK ONLY (external reference {vectors_json} absent — ref/ is gitignored): "
            "compared Xiphos/Fixtures/RustVectors.lean only against this script's Python "
            "re-implementation of Kopis formulas; NOT verified against external Rust prototype vectors"
        )

    if errors:
        print(f"FAIL: {len(errors)} discrepancy(ies) found:", file=sys.stderr)
        for err in errors:
            print(f"  - {err}", file=sys.stderr)
        return 1

    if vectors_json.exists():
        print("OK: Xiphos/Fixtures/RustVectors.lean matches Python reference formulas and external vectors.")
    else:
        print("OK (SELF-CHECK ONLY): Xiphos/Fixtures/RustVectors.lean matches Python reference formulas.")
        print("WARNING: external prototype vector file absent; pass --require-ref to fail closed in CI.", file=sys.stderr)
    print(f"    {ref_status}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
