#!/bin/sh
# Builds pkg/ next to this file: a nightly Rust with rust-src and the target
# wasm32-unknown-unknown, and wasm-bindgen-cli of the version in Cargo.toml.
# Then serve this directory, for example with `python3 -m http.server`.
set -e
cd "$(dirname "$0")"
RUSTFLAGS="-Cpanic=unwind" ${CARGO:-cargo +nightly} build --release \
    --target wasm32-unknown-unknown -Zbuild-std=std,panic_unwind
wasm-bindgen --target web --remove-name-section --out-dir pkg \
    "${CARGO_TARGET_DIR:-target}/wasm32-unknown-unknown/release/rsympy_browser.wasm"
