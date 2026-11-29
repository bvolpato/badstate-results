#!/bin/sh
# BS-001 lean: obligation:orderIsNeeded
# The recorded verdict is: refuted.
# Job ddc430b96217bc4a490f8833516502d37d0508e4f8345ae73295a9ebefff7fe6. Tools: lean 4.36.0. See TOOLS.md.
cd "$(dirname "$0")/job" || exit 1
JOB="$PWD"; mkdir -p .tmp .cache
: "${LEAN:?the directory of lean 4.36.0}"
env LEAN_PATH="$JOB" PATH="$LEAN/bin:/usr/bin:/bin" "$LEAN/bin/lean" "-M" "4096" "-j" "1" "-o" "BinarySearch/Spec.olean" "BinarySearch/Spec.lean" || exit $?
env LEAN_PATH="$JOB" PATH="$LEAN/bin:/usr/bin:/bin" "$LEAN/bin/lean" "-M" "4096" "-j" "1" "-o" "BinarySearch/Controls.olean" "BinarySearch/Controls.lean" || exit $?
env LEAN_PATH="$JOB" PATH="$LEAN/bin:/usr/bin:/bin" "$LEAN/bin/lean" "-M" "4096" "-j" "1" "BadstateAudit.lean" || exit $?
env LEAN_PATH="$JOB" PATH="$LEAN/bin:/usr/bin:/bin" "$LEAN/bin/leanchecker" "BinarySearch.Controls" || exit $?
env LEAN_PATH="$JOB" PATH="$LEAN/bin:/usr/bin:/bin" "sh" "-c" "$LEAN/bin/leanexport BinarySearch.Controls -- BinarySearch.orderIsNeeded > export.txt" || exit $?
env LEAN_PATH="$JOB" PATH="$LEAN/bin:/usr/bin:/bin" "$LEAN/bin/nanoda_bin" "nanoda.json" || exit $?
