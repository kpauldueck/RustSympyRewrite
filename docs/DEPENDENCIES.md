# Crates of others

A program with rsympy contains 7 crates by others, and the tests add a few
more. `cargo test -p rsympy-num --test dependencies` (part of `./ci.sh`,
no network) compares this table with Cargo.lock and with what Cargo says about
each crate. It fails when a crate, version or licence is not in the table, when
a crate of the tests gets into the library, when a licence is not permissive,
and when a crate does not come from crates.io.

`./ci.sh advisories` asks the network what changes without us: known security
holes (the RustSec database, through osv.dev) and withdrawn versions. Last
asked on 2026-12-31: none for the versions below.

| Crate | Version | Licence | Used in | Released | `unsafe` | What for |
|---|---|---|---|---|---|---|
| `dashu-int` | 0.6.4 | MIT OR Apache-2.0 | library | 2026-12-17 | 90 lines | integers of any size |
| `dashu-base` | 0.6.2 | MIT OR Apache-2.0 | library | 2026-12-06 | none | a part of dashu-int |
| `num-modular` | 0.6.5 | Apache-2.0 | library | 2026-08-08 | none | for dashu-int |
| `static_assertions` | 1.1.0 | MIT OR Apache-2.0 | library | 2019-11-03 | 1 line | for dashu-int, only while compiling |
| `cfg-if` | 1.0.5 | MIT OR Apache-2.0 | library | 2026-09-16 | none | for dashu-int, only while compiling |
| `miniz_oxide` | 0.8.9 | MIT OR Zlib OR Apache-2.0 | library | 2025-06-09 | forbidden | PNG files and the packed fonts of rsympy-matplotlib; recordings of the tests |
| `adler2` | 2.0.1 | 0BSD OR MIT OR Apache-2.0 | library | 2025-06-09 | forbidden | for miniz_oxide |
| `cap` | 0.1.2 | MIT OR Apache-2.0 | tests | 2023-03-26 | 12 lines | counts memory, for the test of `set_total_memory_limit` |
| `serde_json` | 1.0.157 | MIT OR Apache-2.0 | tests | 2026-12-07 | 13 lines | reads the answer keys |
| `serde` | 1.0.230 | MIT OR Apache-2.0 | tests | 2026-12-08 | 2 lines | for serde_json, and the reader of the recordings |
| `serde_core` | 1.0.230 | MIT OR Apache-2.0 | tests | 2026-12-08 | 2 lines | for serde_json |
| `itoa` | 1.0.18 | MIT OR Apache-2.0 | tests | 2026-03-20 | 13 lines | for serde_json |
| `memchr` | 2.8.3 | Unlicense OR MIT | tests | 2026-07-08 | 333 lines | for serde_json |
| `zmij` | 1.0.23 | MIT | tests | 2026-07-13 | 70 lines | for serde_json |
| `serde_derive` | 1.0.230 | MIT OR Apache-2.0 | never built | 2026-12-08 | none | in Cargo.lock only, to keep its version equal to serde's |
| `syn` | 3.0.9 | MIT OR Apache-2.0 | never built | 2026-10-12 | 81 lines | for serde_derive |
| `quote` | 1.0.47 | MIT OR Apache-2.0 | never built | 2026-07-19 | none | for serde_derive |
| `proc-macro2` | 1.0.107 | MIT OR Apache-2.0 | never built | 2026-07-19 | 6 lines | for serde_derive |
| `unicode-ident` | 1.0.27 | (MIT OR Apache-2.0) AND Unicode-3.0 | never built | 2026-10-12 | 2 lines | for proc-macro2 |

`unsafe` counts the lines of a crate's `src` that contain the word outside
comments (`grep`), tests included, whether that part is built or not.

## What the numbers say

- **`unsafe` in the library** is dashu-int's alone. Our own crates forbid it.
- **dashu** (dashu-int, dashu-base, num-modular) is the work of mostly one
  person. It is released often, and versions before 0.6.4 multiplied wrongly
  past 4,000 words, so a new version is taken only after the whole of `./ci.sh`. It is also
  the one crate that rsympy cannot do without.
- **static_assertions** and **cap** had no release for years. Both are finished
  more than abandoned: the first has no code in the program, the second
  is only in a test.
- **miniz_oxide** could be replaced by a few hundred lines of our own. It has
  no `unsafe` and is in Rust's own standard library, so that would be a loss.
- **num-modular** is under Apache-2.0 only: a program with rsympy has to carry
  that licence's text, whatever it chooses for the others.
- dashu-base and dashu-int do not have the texts of their licences in their
  packages. They are in <https://github.com/cmpute/dashu>. dashu-int has a
  NOTICE.md with the MIT notice of ibig, on which it is built.

Taken out on 2026-12-31: num-order (a default feature of dashu-int that nothing
used), and flate2, crc32fast, simd-adler32 and a second miniz_oxide (they
unpacked the recordings of the tests).

## Before adding a crate

1. Is it needed, or are these a few lines? If only tests need it, it belongs
   under `[dev-dependencies]`.
2. Pure Rust, permissive (never GPL, LGPL or MPL), alive, and without holes in
   `./ci.sh advisories`.
3. Switch off default features that are not used.
4. Add the row here. The licence must be written as in the crate's Cargo.toml.
