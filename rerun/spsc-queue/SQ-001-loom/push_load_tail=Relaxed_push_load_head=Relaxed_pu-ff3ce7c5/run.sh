#!/bin/sh
# SQ-001 loom: push_load_tail=Relaxed,push_load_head=Relaxed,push_store_tail=Relaxed,pop_load_head=Relaxed,pop_load_tail=Relaxed,pop_store_head=Relaxed
# The recorded verdict is: refuted.
# Job 653e517f220eec8d91e70239c0c16c0047b68d4878158cbcc586e8604e466852. Tools: rust 1.99.1. See TOOLS.md.
cd "$(dirname "$0")/job" || exit 1
JOB="$PWD"; mkdir -p .tmp .cache
: "${RUST:?the directory of rust 1.99.1}"
env PATH="$RUST/bin:/usr/bin:/bin" CARGO_HOME="$JOB/.cache/cargo" CARGO_TARGET_DIR="$JOB/.cache/target" RUSTFLAGS="" CARGO_TERM_COLOR="never" CARGO_NET_RETRY="5" "$RUST/bin/cargo" "fetch" "--locked" "--manifest-path" "src/Cargo.toml" || exit $?
env PATH="$RUST/bin:/usr/bin:/bin" CARGO_HOME="$JOB/.cache/cargo" CARGO_TARGET_DIR="$JOB/.cache/target" RUSTFLAGS="" CARGO_TERM_COLOR="never" CARGO_NET_RETRY="5" "$RUST/bin/cargo" "build" "--release" "--offline" "--locked" "--manifest-path" "src/Cargo.toml" "--bin" "spsc_loom" || exit $?
env "sh" "-c" "for try in 1 2 3 4 5 6 7 8 9; do cp \"\$1\" program && exit 0; sleep 0.3; done; exit 1" "copy" "$JOB/.cache/target/release/spsc_loom" || exit $?
env "$JOB/program" "--N=2" "--K=3" "--push_load_tail=Relaxed" "--push_load_head=Relaxed" "--push_store_tail=Relaxed" "--pop_load_head=Relaxed" "--pop_load_tail=Relaxed" "--pop_store_head=Relaxed" || exit $?
