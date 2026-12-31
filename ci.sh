#!/usr/bin/env bash
# Local CI: every check the project gates on, in one command.
#
#   ./ci.sh                 run everything (Rust checks, then the oracle)
#   ./ci.sh rust            formatting, lints and tests only
#   ./ci.sh oracle          regenerate the answer key and check it is unchanged
#   ./ci.sh suite [...]     replay all of SymPy's own tests and print the score
#                           (needs the recordings; options: docs/PORTING.md)
#   ./ci.sh suite-record    record SymPy's own tests (about two hours;
#                           can be stopped and continued)
#   ./ci.sh docs [MODULE..] compare the examples in SymPy's docstrings and pages, such
#                           as sympy.series or doc/src/tutorials (all: two minutes)
#   ./ci.sh direct [MODULE..]
#                           run the source of SymPy's own tests (3 min)
#   ./ci.sh api [MODULE..]  call SymPy's public functions, classes, methods and
#                           properties, and compare (all: a minute)
#   ./ci.sh first [--update]
#                           what the first problem of a process costs, against
#                           oracle/bench/first_call.json (10 s; also a part of
#                           `direct` without a module)
#   ./ci.sh advisories      ask the network for known security holes in the crates
#                           that we use, and for withdrawn versions
#   ./ci.sh install-hook    run ./ci.sh automatically before every `git push`
#
# Needs: a Rust toolchain with rustfmt and clippy (https://rustup.rs), and
# Python 3.13. The first oracle run creates .venv/ with the pinned SymPy;
# set PYTHON=/path/to/python to use an existing environment instead.
#
# The oracle step reruns every generator (oracle/gen_*.py), which rewrite
# oracle/cases/, oracle/diff/ and the crates' generated*.rs from live SymPy,
# under two hash seeds, and fails if either run changes a committed file.
# Those files are generated, never hand-edited, so nothing is lost.

set -euo pipefail
cd "$(dirname "$0")"

step() { printf '\n\033[1m==> %s\033[0m\n' "$*"; }
fail() { printf '\n\033[31mFAILED: %s\033[0m\n' "$*" >&2; exit 1; }

rust_checks() {
    command -v cargo >/dev/null || fail "cargo not found; install Rust from https://rustup.rs"
    cargo fmt --version >/dev/null 2>&1 || fail "rustfmt missing; run: rustup component add rustfmt"
    cargo clippy --version >/dev/null 2>&1 || fail "clippy missing; run: rustup component add clippy"

    step "cargo fmt --check"
    cargo fmt --all --check || fail "formatting; run: cargo fmt --all"

    step "crates of others against docs/DEPENDENCIES.md"
    cargo test -q -p rsympy-num --test dependencies || fail "a crate that is not in docs/DEPENDENCIES.md"

    # Each new clippy has new rules, so only the one of the Rust version in
    # Cargo.toml decides; a newer one just shows what it would like better.
    step "cargo clippy"
    local wanted; wanted=$(sed -n 's/^rust-version = "\(.*\)"/\1/p' Cargo.toml)
    if [[ "$(cargo clippy --version)" == *" 0.1.${wanted#1.}"* ]]; then
        cargo clippy --workspace --all-targets -- -D warnings || fail "clippy warnings"
    else
        cargo clippy --workspace --all-targets || fail "clippy"
    fi

    step "cargo test"
    cargo test --workspace || fail "tests"
}

python_env() {
    if [[ -n "${PYTHON:-}" ]]; then
        echo "$PYTHON"
        return
    fi
    if [[ ! -x .venv/bin/python ]]; then
        local py
        py="$(command -v python3.13 || command -v python3 || true)"
        [[ -n "$py" ]] || fail "Python 3.13 not found"
        step "creating .venv with the pinned SymPy" >&2
        "$py" -m venv .venv >&2
        .venv/bin/pip install --quiet -r oracle/requirements.txt >&2
    fi
    echo .venv/bin/python
}

# Installs a package that SymPy must not see everywhere into oracle/.NAME.
beside_sympy() {
    local py="$1" name="$2" package="$3"
    if ! "$py" -c "import $name" 2>/dev/null && [[ ! -d "oracle/.$name" ]]; then
        "$py" -m pip install --quiet --target "oracle/.$name" "$package" \
            || fail "installing $package"
    fi
}

oracle_checks() {
    local py
    py="$(python_env)"
    "$py" -c 'import sys; assert sys.version_info[:2] == (3, 13), sys.version' \
        || fail "the oracle needs Python 3.13 (set PYTHON=/path/to/python3.13)"
    # Two generators run SymPy's ANTLR parsers; see oracle/antlr_runtime.py.
    beside_sympy "$py" antlr4 antlr4-python3-runtime==4.11.1
    export SYMPY_GROUND_TYPES=python
    step "the Python lines of docs/MOVING.md"
    "$py" -W ignore oracle/moving.py || fail "docs/MOVING.md differs from SymPy"
    for seed in 0 1; do
        step "regenerating the answer key (PYTHONHASHSEED=$seed)"
        PYTHONHASHSEED=$seed "$py" oracle/gen_cases.py
        PYTHONHASHSEED=$seed "$py" oracle/gen_diff.py
        PYTHONHASHSEED=$seed "$py" oracle/gen_core_tables.py
        # Independent of each other, so one per CPU at a time.
        printf '%s\n' oracle/gen_diff_*.py oracle/gen_tables_*.py \
            | PYTHONHASHSEED=$seed xargs -P "$(nproc)" -n 1 "$py" \
            || fail "a generator failed (seed $seed)"
        local generated=(oracle/cases oracle/diff ':(glob)crates/**/generated*.rs'
            ':(glob)crates/**/generated*.py')
        git diff --exit-code --stat -- "${generated[@]}" \
            || fail "regenerated answers differ from the committed ones (seed $seed); see git diff"
        if [[ -n "$(git ls-files --others --exclude-standard -- "${generated[@]}")" ]]; then
            git ls-files --others --exclude-standard -- "${generated[@]}"
            fail "generators wrote files that are not committed (seed $seed)"
        fi
    done
}

# Not part of the default run: the recordings are not all in git, and the
# default `cargo test` already replays the part that is (see docs/PORTING.md,
# "SymPy's own tests").
suite() {
    step "replaying SymPy's own tests"
    RSYMPY_SUITE=all cargo test --release -p rsympy --test suite -- "$@" \
        || fail "SymPy's own tests: a wrong answer, or fewer passes than the baseline"
}

# Not part of the default run either: it asks SymPy live, and `not the same`
# may only go down (oracle/docs_baseline.json).
docs() {
    local py
    py="$(python_env)"
    beside_sympy "$py" antlr4 antlr4-python3-runtime==4.11.1
    beside_sympy "$py" numpy numpy==2.5.5
    step "comparing the examples in SymPy's documentation"
    cargo build --release -p rsympy --example ask || fail "building the example 'ask'"
    PYTHONHASHSEED=0 SYMPY_GROUND_TYPES=python "$py" -W ignore oracle/docs_examples.py "$@" \
        || fail "SymPy's documentation: more examples than before are not the same"
}

# Like `docs`, but the tests that pass may only become more
# (oracle/direct_baseline.json).
direct() {
    local py
    py="$(python_env)"
    beside_sympy "$py" antlr4 antlr4-python3-runtime==4.11.1
    beside_sympy "$py" numpy numpy==2.5.5
    step "running the source of SymPy's own tests"
    cargo build --release -p rsympy --example ask || fail "building the example 'ask'"
    PYTHONHASHSEED=0 SYMPY_GROUND_TYPES=python "$py" -W ignore oracle/direct.py "$@" \
        || fail "the source of SymPy's own tests: fewer pass than before"
    if [[ $# -eq 0 ]]; then
        # Again with rsympy's own numpy, scipy and matplotlib (oracle/direct_packages_baseline.json).
        beside_sympy "$py" scipy scipy==1.18.1
        beside_sympy "$py" matplotlib matplotlib==3.11.2
        step "running the source of the tests that use numpy, scipy or matplotlib, with them"
        PYTHONHASHSEED=0 SYMPY_GROUND_TYPES=python "$py" -W ignore oracle/direct.py --packages \
            || fail "SymPy's own tests with numpy, scipy and matplotlib: fewer pass than before"
    fi
    if [[ $# -eq 0 && -n "$(other_release)" ]]; then
        echo "not compared: the first problem of a process ($(other_release)changes the release build)"
    elif [[ $# -eq 0 ]]; then
        first
    fi
}

# What makes the release build another one than the project's.
other_release() {
    env | grep -oE '^(CARGO_PROFILE_RELEASE_[A-Z_]*|RUSTFLAGS)=' | tr '=\n' '  ' || true
}

# A table that is built at its first use slows down every start of a program.
first() {
    step "the first problem of a process"
    [[ -z "$(other_release)" ]] \
        || fail "$(other_release)changes the release build, which the baseline is not from: unset it"
    cargo build --release -p rsympy --example ask || fail "building the example 'ask'"
    "$(python_env)" oracle/bench/first_call.py "$@" \
        || fail "the first problem of a process costs more than before"
}

# Like `docs` (oracle/api_baseline.json).
api() {
    local py
    py="$(python_env)"
    beside_sympy "$py" antlr4 antlr4-python3-runtime==4.11.1
    beside_sympy "$py" numpy numpy==2.5.5
    step "comparing SymPy's public names"
    cargo build --release -p rsympy --example ask || fail "building the example 'ask'"
    PYTHONHASHSEED=0 SYMPY_GROUND_TYPES=python "$py" -W ignore oracle/api.py "$@" \
        || fail "SymPy's public names: more than before are not answered alike"
}

suite_record() {
    local py="${SUITE_PYTHON:-}"
    if [[ -z "$py" ]]; then
        py="$(python_env)"
        "$py" -c 'import pytest, hypothesis' 2>/dev/null \
            || "$py" -m pip install --quiet -r oracle/suite/requirements.txt \
            || fail "installing oracle/suite/requirements.txt"
    fi
    step "recording SymPy's own tests"
    PYTHONHASHSEED=0 SYMPY_GROUND_TYPES=python "$py" oracle/suite/record.py "$@" \
        || fail "recording"
}

install_hook() {
    local hook
    hook="$(git rev-parse --git-path hooks)/pre-push"
    printf '#!/bin/sh\n# Installed by ./ci.sh install-hook\nexec ./ci.sh\n' > "$hook"
    chmod +x "$hook"
    echo "Installed $hook: ./ci.sh now runs before every git push (skip once with git push --no-verify)."
}

# Not part of the default run: it needs the network, and its answer changes
# without a change here.
advisories() {
    step "known security holes in the crates of Cargo.lock"
    "$(python_env)" oracle/advisories.py || fail "see docs/DEPENDENCIES.md"
}

case "${1:-all}" in
    all) rust_checks; oracle_checks ;;
    rust) rust_checks ;;
    oracle) oracle_checks ;;
    suite) suite "${@:2}" ;;
    suite-record) suite_record "${@:2}" ;;
    docs) docs "${@:2}" ;;
    direct) direct "${@:2}" ;;
    api) api "${@:2}" ;;
    first) first "${@:2}" ;;
    advisories) advisories ;;
    install-hook) install_hook; exit 0 ;;
    *) fail "unknown step '$1' (use: all, rust, oracle, suite, suite-record, direct, docs, api, first, advisories, install-hook)" ;;
esac

printf '\n\033[32mAll checks passed.\033[0m\n'
