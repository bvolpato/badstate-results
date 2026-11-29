#!/bin/sh
# RF-003 rsim: nodes=5,seed=3
# The recorded verdict is: holds.
# Job 0619fa62ee251fa49cfef24521ce77a66fd0c3d1b2a0da6f05c962c8f82f1b04. Tools: rust 1.99.1. See TOOLS.md.
cd "$(dirname "$0")/job" || exit 1
JOB="$PWD"; mkdir -p .tmp .cache
: "${RUST:?the directory of rust 1.99.1}"
env PATH="$RUST/bin:/usr/bin:/bin" CARGO_HOME="$JOB/.cache/cargo" CARGO_TARGET_DIR="$JOB/.cache/target" RUSTFLAGS="" CARGO_TERM_COLOR="never" CARGO_NET_RETRY="5" "$RUST/bin/cargo" "fetch" "--locked" "--manifest-path" "src/Cargo.toml" || exit $?
env PATH="$RUST/bin:/usr/bin:/bin" CARGO_HOME="$JOB/.cache/cargo" CARGO_TARGET_DIR="$JOB/.cache/target" RUSTFLAGS="" CARGO_TERM_COLOR="never" CARGO_NET_RETRY="5" "$RUST/bin/cargo" "build" "--release" "--offline" "--locked" "--manifest-path" "src/Cargo.toml" "--bin" "rsim" || exit $?
env "sh" "-c" "for try in 1 2 3 4 5 6 7 8 9; do cp \"\$1\" program && exit 0; sleep 0.3; done; exit 1" "copy" "$JOB/.cache/target/release/rsim" || exit $?
env "$JOB/program" "--runs=120000" "--steps=500" "--nodes=5" "--seed=3" || exit $?
