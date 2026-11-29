#!/bin/sh
# SQ-001 loom: push_load_tail=Acquire,push_load_head=Acquire,push_store_tail=Release,pop_load_head=Relaxed,pop_load_tail=Acquire,pop_store_head=Release
# The recorded verdict is: holds.
# Job 8179fab0c3518049317dd04b7002b861d8fe1e10a93dc9dc01749fe6867e7430. Tools: rust 1.99.1. See TOOLS.md.
cd "$(dirname "$0")/job" || exit 1
JOB="$PWD"; mkdir -p .tmp .cache
: "${RUST:?the directory of rust 1.99.1}"
env PATH="$RUST/bin:/usr/bin:/bin" CARGO_HOME="$JOB/.cache/cargo" CARGO_TARGET_DIR="$JOB/.cache/target" RUSTFLAGS="" CARGO_TERM_COLOR="never" CARGO_NET_RETRY="5" "$RUST/bin/cargo" "fetch" "--locked" "--manifest-path" "src/Cargo.toml" || exit $?
env PATH="$RUST/bin:/usr/bin:/bin" CARGO_HOME="$JOB/.cache/cargo" CARGO_TARGET_DIR="$JOB/.cache/target" RUSTFLAGS="" CARGO_TERM_COLOR="never" CARGO_NET_RETRY="5" "$RUST/bin/cargo" "build" "--release" "--offline" "--locked" "--manifest-path" "src/Cargo.toml" "--bin" "spsc_loom" || exit $?
env "sh" "-c" "for try in 1 2 3 4 5 6 7 8 9; do cp \"\$1\" program && exit 0; sleep 0.3; done; exit 1" "copy" "$JOB/.cache/target/release/spsc_loom" || exit $?
env "$JOB/program" "--N=2" "--K=3" "--push_load_tail=Acquire" "--push_load_head=Acquire" "--push_store_tail=Release" "--pop_load_head=Relaxed" "--pop_load_tail=Acquire" "--pop_store_head=Release" || exit $?
