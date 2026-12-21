## Summary

Describe the mechanism changed, the invariant preserved or added, and any corresponding Lean 4 theorem or differential test updates.

## Verification Checklist

- [ ] `python3 scripts/check_spdx.py` passes (2-line `Apache-2.0` SPDX headers and pure LF line endings).
- [ ] `Cargo.lock` retains zero external `crates.io` dependencies (`cargo deny check`).
- [ ] Every Rust crate retains `#![forbid(unsafe_code)]`, and individual `.rs`, `.js`, and `.css` modules remain under 500 lines.
- [ ] `cd lean && lake build && lake env lean Vericore/AxiomCheck.lean` passes with `0 sorryAx` and `0 Classical.choice`.
- [ ] `cargo fmt --all -- --check`, `cargo clippy --workspace --all-targets -- -D warnings`, and `cargo test --workspace` pass.
- [ ] `cargo run -p vericore-cli -- certify --lean-dir lean --crates-dir crates` reports `0` findings across `VC001` through `VC004`.
- [ ] `python3 scripts/build_cdylib.py`, `python3 scripts/test_examples.py`, and `python3 scripts/build_web.py` pass without breaking ABI symbols in `include/vericore.h`.
