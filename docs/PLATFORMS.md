# Where rsympy runs

rsympy is written in safe Rust without C libraries, so it goes wherever Rust
goes. What was tried, on 31 December 2026 with Rust 1.97 (`./ci.sh` does not
repeat it, except for the first line):

| System | State |
|---|---|
| Linux, x86-64 | the one that all of `./ci.sh` checks |
| Linux, x86, 32 bits (`i686-unknown-linux-musl`) | run: SymPy's test suite and 1,934 random problems |
| Windows, x86-64 (`x86_64-pc-windows-gnu`) | run in Wine: 963 random problems, `homework.rs` |
| Linux, ARM, 64 bits (`aarch64-unknown-linux-musl`) | run in QEMU: 481 random problems, `homework.rs` |
| Browsers (`wasm32-unknown-unknown`) | run in Chromium 159: `examples/browser` |
| WebAssembly outside browsers (`wasm32-wasip1`) | run in the engines of Chrome (V8 13.6: 963 random problems) and of Safari (JavaScriptCore in Bun 1.4: 370), `homework.rs` |
| macOS, ARM (`aarch64-apple-darwin`) | only compiled (`cargo check`): nobody had a Mac |

Not tried: Android and iOS, Firefox, `x86_64-pc-windows-msvc`, and machines
that store the high byte first.

The random problems (`oracle/fuzz.py`, all kinds) had the same answers as on
x86-64 Linux, to the letter. Of the 11,156 tests of SymPy's suite that pass
there, 11,142 pass with 32 bits. The other 14 compute with machine floats,
mostly the points of plots, and differ in the last digit: `sin`, `exp` and
their like come from the C library of the system (here musl instead of glibc),
and each rounds them in its own way. Python takes them from there too, so SymPy
should differ likewise (not tried). What `evalf` computes does not depend on it.

## Browsers

`examples/browser` is a page with a web worker that runs rsympy; its
`build.sh` builds it. What is special there:

- **Errors have to unwind.** rsympy passes SymPy's exceptions on by unwinding,
  and Rust's standard library for browsers comes without it. So it is built
  again, from the component `rust-src`:

      RUSTC_BOOTSTRAP=1 RUSTFLAGS="-Cpanic=unwind" cargo build --release \
          --target wasm32-unknown-unknown -Zbuild-std=std,panic_unwind

  `-Zbuild-std` is not a stable option of Cargo. A nightly Rust takes it, and
  with `RUSTC_BOOTSTRAP=1` so does the stable one, though nobody promises that.
  This ends when Rust ships that library with unwinding, or makes `build-std`
  stable; the [page of the target][wasm] says that neither is planned soon.
  With nothing but stable options it goes through Emscripten
  (`wasm32-unknown-emscripten`, which unwinds as it comes): `homework.rs` and
  240 problems had the same answers there, size and speed are the same too. But
  Emscripten must be the version that Rust's own library was built with (6.0.2
  for Rust 1.97), and calls from JavaScript have to be written by hand.

[wasm]: https://doc.rust-lang.org/stable/rustc/platform-support/wasm32-unknown-unknown.html

- **The browser must not be too old.** V8 12.4 (Chrome 124 and Node.js 22, from
  2024) crashes while it collects garbage during such an error. V8 13.6 (Chrome
  136 and Node.js 24, from 2025) does not.
- **There is no thread for calculations.** They run on the calling thread, so
  call from a web worker, or the page stands still meanwhile.
- **There is no clock.** Time limits only work after
  `rsympy::num::clock::set_clock`, as in the example. A step that does not look
  at the clock cannot be left alone as on other systems. To be sure, end the
  worker from the page after a while.
- **The stack is small.** The engine gives calls about a megabyte, and nobody
  can ask how much is left. Expressions with 300 levels were fine. With 1,000
  levels some functions fill it: JavaScript gets a `RangeError`, and the program
  has stopped in the middle, so its memory must not be used again. The example
  starts a new worker then. Long before that, text nested in more than about 50
  brackets is a `RecursionError`.
- **Size.** @SIZE@
- **Speed.** Loading takes 0.3 seconds from the same machine. Each part of the
  program is slow the first time, because the browser still compiles it: 20
  different school problems took 0.6 seconds in all, where the Linux program
  takes 25 ms. The same problems again take about 130 ms, 5 times as long as on
  Linux (measured while the machine was busy).

## For who works on rsympy

- A `usize` can have 32 bits: `i * i` for `i: usize` overflows, silently in a
  release build. Count in `u64` where values are more than indices.
- A word of `dashu_int` can have 32 bits as well: use
  `rsympy_num::limbs::{words_of, of_words}` instead of `as_words` and
  `from_words`.
- Take `Instant` from `rsympy_num::clock`, and a large stack from
  `crate::stack::with_room` in the core: the ones in `std` do not exist in browsers.
- The suite with 32 bits needs nothing but Rust's own linker and takes a
  few minutes. Overflow checks make silent mistakes loud:

      export CARGO_TARGET_I686_UNKNOWN_LINUX_MUSL_LINKER=rust-lld
      export CARGO_PROFILE_RELEASE_OVERFLOW_CHECKS=true
      RSYMPY_SUITE=all cargo test --release -p rsympy --test suite \
          --target i686-unknown-linux-musl

- `examples/ask.rs` works everywhere, so `oracle/fuzz.py` can ask any build:
  set `RSYMPY_ASK` to a script that starts it in Wine, Node.js or an emulator.
