#!/bin/sh
# SO-001 lean: assembly
# The recorded verdict is: holds.
# Job df7403c297c7a5fb3b61c6d3d1e4f01dd6b2926986a3f490f39196bee41c8cd5. Tools: lean 4.36.0. See TOOLS.md.
cd "$(dirname "$0")/job" || exit 1
JOB="$PWD"; mkdir -p .tmp .cache
: "${LEAN:?the directory of lean 4.36.0}"
env LEAN_PATH="$JOB" PATH="$LEAN/bin:/usr/bin:/bin" "$LEAN/bin/lean" "-M" "4096" "-j" "1" "-o" "Sorting/Spec.olean" "Sorting/Spec.lean" || exit $?
env LEAN_PATH="$JOB" PATH="$LEAN/bin:/usr/bin:/bin" "$LEAN/bin/lean" "-M" "4096" "-j" "1" "-o" "Sorting/MergeKeepsAll.olean" "Sorting/MergeKeepsAll.lean" || exit $?
env LEAN_PATH="$JOB" PATH="$LEAN/bin:/usr/bin:/bin" "$LEAN/bin/lean" "-M" "4096" "-j" "1" "-o" "Sorting/MergeKeepsOrder.olean" "Sorting/MergeKeepsOrder.lean" || exit $?
env LEAN_PATH="$JOB" PATH="$LEAN/bin:/usr/bin:/bin" "$LEAN/bin/lean" "-M" "4096" "-j" "1" "-o" "Sorting/SortKeepsAll.olean" "Sorting/SortKeepsAll.lean" || exit $?
env LEAN_PATH="$JOB" PATH="$LEAN/bin:/usr/bin:/bin" "$LEAN/bin/lean" "-M" "4096" "-j" "1" "-o" "Sorting/SortOrders.olean" "Sorting/SortOrders.lean" || exit $?
env LEAN_PATH="$JOB" PATH="$LEAN/bin:/usr/bin:/bin" "$LEAN/bin/lean" "-M" "4096" "-j" "1" "-o" "Sorting/Correct.olean" "Sorting/Correct.lean" || exit $?
env LEAN_PATH="$JOB" PATH="$LEAN/bin:/usr/bin:/bin" "$LEAN/bin/lean" "-M" "4096" "-j" "1" "-o" "Sorting/Controls.olean" "Sorting/Controls.lean" || exit $?
env LEAN_PATH="$JOB" PATH="$LEAN/bin:/usr/bin:/bin" "$LEAN/bin/lean" "-M" "4096" "-j" "1" "-o" "BadstateFinal.olean" "BadstateFinal.lean" || exit $?
env LEAN_PATH="$JOB" PATH="$LEAN/bin:/usr/bin:/bin" "$LEAN/bin/lean" "-M" "4096" "-j" "1" "BadstateAudit.lean" || exit $?
env LEAN_PATH="$JOB" PATH="$LEAN/bin:/usr/bin:/bin" "$LEAN/bin/leanchecker" "BadstateFinal" || exit $?
env LEAN_PATH="$JOB" PATH="$LEAN/bin:/usr/bin:/bin" "sh" "-c" "$LEAN/bin/leanexport BadstateFinal -- BadstateFinal.mergeKeepsAll BadstateFinal.mergeKeepsOrder BadstateFinal.sortKeepsAll BadstateFinal.sortOrders BadstateFinal.correct BadstateFinal.duplicatesAreCaught BadstateFinal.orderIsNeeded > export.txt" || exit $?
env LEAN_PATH="$JOB" PATH="$LEAN/bin:/usr/bin:/bin" "$LEAN/bin/nanoda_bin" "nanoda.json" || exit $?
