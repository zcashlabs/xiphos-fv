# xiphos-fv

Lean 4 formalization workspace for Xiphos.

## Scope

Headline proofs cover **selective hybrid confidentiality with adaptive post-challenge queries**
(challenge fixed before queries) and **published-key unlinkability**; adaptive challenge
selection, a standalone real-or-random KEM experiment, and ciphertext anonymity are **not**
formalized. See [Xiphos/TrustedDefs.lean](Xiphos/TrustedDefs.lean) and
[docs/wave12-status.md](docs/wave12-status.md) for exact theorem boundaries (including fixed QROM
oracle schedules, equal-seed-discarded QROM unlinkability, projected decapsulation queries, and
experimental U-12 vs. draft closure status).

## Build and Checks

```bash
lake exe cache get
lake build --wfail
bash scripts/check_endpoint_census.sh
bash scripts/check_csimp_census.sh
bash scripts/check_no_umbrella_imports.sh
bash scripts/check_build_coverage.sh
python3 scripts/check_rust_vectors.py
```

## License

Dual-licensed under `MIT OR Apache-2.0`:

- [LICENSE-MIT](LICENSE-MIT)
- [LICENSE-APACHE](LICENSE-APACHE)
