#!/bin/sh
# Builds pkg/ next to this file. Once before:
#
#     rustup target add wasm32-unknown-unknown
#     rustup component add rust-src
#     cargo install wasm-bindgen-cli --version 0.2.132
#
# (the version in Cargo.toml). Then serve this directory, for example with
# `python3 -m http.server`. `split.mjs` makes the first download smaller.
set -e
cd "$(dirname "$0")"
# Only a nightly Rust takes `-Z`, or any other with RUSTC_BOOTSTRAP=1.
RUSTC_BOOTSTRAP=1 RUSTFLAGS="-Cpanic=unwind" cargo build --release \
    --target wasm32-unknown-unknown -Zbuild-std=std,panic_unwind
wasm-bindgen --target web --remove-name-section --out-dir pkg \
    "${CARGO_TARGET_DIR:-target}/wasm32-unknown-unknown/release/rsympy_browser.wasm"
