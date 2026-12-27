# xiphos-fv

Lean 4 formalization workspace for Xiphos.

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
