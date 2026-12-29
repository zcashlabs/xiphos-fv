# Wave 14 Gate Log (`wave14-game-fidelity`, base `11bc5bd`)

Append-only gate record for Wave 14. Every worker commit accepted onto `wave14-game-fidelity` and
every integration commit must have a row recording its SHA, each required skill/gate result, mutation
kills, and overall `PASS` / `FAIL`. Commits without a passing row are rejected.

- **Base branch:** `wave13-joint-inhabitant` @ `11bc5bd50c0a1e91fd81ec386232f6668e2a76a0` (rebased onto Part A `main` @ `c31316af629a54655eb9f564e877d7f86f465291`, Lean CI run [`52639703198`](https://github.com/zcashlabs/xiphos-fv/actions/runs/52639703198) succeeded)
- **Push policy:** Push `wave14-game-fidelity` **only**; never touch `main`.
- **Standard axioms only:** `[propext, Classical.choice, Quot.sound]`; zero `sorry`, `admit`, `axiom`, `native_decide`, `@[csimp]`, or umbrella Mathlib imports.
- **Endpoint census baseline:** `289` endpoints, `1,219` pins (`1,005 assert_axioms` [`T0=113, T1=77, T2=815`] + `214 assert_computable` [`T0=59, T1=0, T2=155`], `0 +native`).

| SHA | Workstream | Module / Scope | `fv-preflight` | `proof-comment-style` | `spec-fidelity-audit` | `auditor` | Mutations | `lake build --wfail` | Censuses | Rust vectors | Pins | Result |
|---|---|---|---|---|---|---|---|---|---|---|---|---|
| `11bc5bd` | baseline | `wave13-joint-inhabitant` (rebased onto `c31316a`) | PASS | PASS | PASS (Part A `c31316a`) | PASS (seq `63` + W13 committee `MERGE`) | W13: `5` sem, `1` type, `1` `maxRecDepth` | PASS (`3,262` jobs) | PASS (`289` ep, `0` csimp, `66` mod) | PASS (`EXTERNAL-REF VERIFIED`) | `1,219` (`1005/214`, `0 +nat`) | **PASS** |
