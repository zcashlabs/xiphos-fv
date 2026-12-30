# xiphos-fv

Lean 4 formalization workspace for Xiphos.

## Review the claims

Start with the [cryptographer’s guide](docs/review.md) and
[ReviewSurface.lean](Xiphos/ReviewSurface.lean). The headline results cover selective hybrid
confidentiality in the classical ROM with adaptive post-challenge queries and published-key
unlinkability. The quantum confidentiality reductions remain conditional.

The [separate extensions](docs/wave14-status.md) study adaptive challenges, KEM games,
recipient anonymity, wire parsing and other variants. Their assumptions and conclusions differ.
[TrustedDefs.lean](Xiphos/TrustedDefs.lean) retains the compatibility index.

## Build and Checks

```bash
lake exe cache get
lake build --wfail
bash scripts/check_endpoint_census.sh
bash scripts/check_csimp_census.sh
bash scripts/check_no_umbrella_imports.sh
bash scripts/check_build_coverage.sh
python3 scripts/check_rust_vectors.py --vectors-json vectors/xiphos768.json --require-ref
lake env lean scripts/review_inventory.lean
python3 scripts/check_review_mutations.py
```

## License

Dual-licensed under `MIT OR Apache-2.0`:

- [LICENSE-MIT](LICENSE-MIT)
- [LICENSE-APACHE](LICENSE-APACHE)
