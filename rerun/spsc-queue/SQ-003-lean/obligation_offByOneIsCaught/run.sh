#!/bin/sh
# SQ-003 lean: obligation:offByOneIsCaught
# The recorded verdict is: refuted.
# Job 4340bbbaf07cfc113094a6e470f54b7df25b79d0e9f3ce9bc4095e39208f879c. Tools: lean 4.36.0. See TOOLS.md.
cd "$(dirname "$0")/job" || exit 1
JOB="$PWD"; mkdir -p .tmp .cache
: "${LEAN:?the directory of lean 4.36.0}"
env LEAN_PATH="$JOB" PATH="$LEAN/bin:/usr/bin:/bin" "$LEAN/bin/lean" "-M" "4096" "-j" "1" "-o" "Spsc/Spec.olean" "Spsc/Spec.lean" || exit $?
env LEAN_PATH="$JOB" PATH="$LEAN/bin:/usr/bin:/bin" "$LEAN/bin/lean" "-M" "4096" "-j" "1" "-o" "Spsc/Controls.olean" "Spsc/Controls.lean" || exit $?
env LEAN_PATH="$JOB" PATH="$LEAN/bin:/usr/bin:/bin" "$LEAN/bin/lean" "-M" "4096" "-j" "1" "BadstateAudit.lean" || exit $?
env LEAN_PATH="$JOB" PATH="$LEAN/bin:/usr/bin:/bin" "$LEAN/bin/leanchecker" "Spsc.Controls" || exit $?
env LEAN_PATH="$JOB" PATH="$LEAN/bin:/usr/bin:/bin" "sh" "-c" "$LEAN/bin/leanexport Spsc.Controls -- Spsc.offByOneIsCaught > export.txt" || exit $?
env LEAN_PATH="$JOB" PATH="$LEAN/bin:/usr/bin:/bin" "$LEAN/bin/nanoda_bin" "nanoda.json" || exit $?
