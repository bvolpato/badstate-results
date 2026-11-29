#!/bin/sh
# PX-001 lean: obligation:highestIsNeeded
# The recorded verdict is: refuted.
# Job 3869bf7df133f50411108f4ed3c1d1d74b06a6891152f91bf24e18c1f9dc0512. Tools: lean 4.36.0. See TOOLS.md.
cd "$(dirname "$0")/job" || exit 1
JOB="$PWD"; mkdir -p .tmp .cache
: "${LEAN:?the directory of lean 4.36.0}"
env LEAN_PATH="$JOB" PATH="$LEAN/bin:/usr/bin:/bin" "$LEAN/bin/lean" "-M" "4096" "-j" "1" "-o" "Paxos/Spec.olean" "Paxos/Spec.lean" || exit $?
env LEAN_PATH="$JOB" PATH="$LEAN/bin:/usr/bin:/bin" "$LEAN/bin/lean" "-M" "4096" "-j" "1" "-o" "Paxos/Controls.olean" "Paxos/Controls.lean" || exit $?
env LEAN_PATH="$JOB" PATH="$LEAN/bin:/usr/bin:/bin" "$LEAN/bin/lean" "-M" "4096" "-j" "1" "BadstateAudit.lean" || exit $?
env LEAN_PATH="$JOB" PATH="$LEAN/bin:/usr/bin:/bin" "$LEAN/bin/leanchecker" "Paxos.Controls" || exit $?
env LEAN_PATH="$JOB" PATH="$LEAN/bin:/usr/bin:/bin" "sh" "-c" "$LEAN/bin/leanexport Paxos.Controls -- Paxos.highestIsNeeded > export.txt" || exit $?
env LEAN_PATH="$JOB" PATH="$LEAN/bin:/usr/bin:/bin" "$LEAN/bin/nanoda_bin" "nanoda.json" || exit $?
