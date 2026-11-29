#!/bin/sh
# RF-001 lean: obligation:meetingIsNeeded
# The recorded verdict is: refuted.
# Job 427c574e4496d38faefe6906ea59942b782e30cf5adafe4e0f63b7dda3180694. Tools: lean 4.36.0. See TOOLS.md.
cd "$(dirname "$0")/job" || exit 1
JOB="$PWD"; mkdir -p .tmp .cache
: "${LEAN:?the directory of lean 4.36.0}"
env LEAN_PATH="$JOB" PATH="$LEAN/bin:/usr/bin:/bin" "$LEAN/bin/lean" "-M" "4096" "-j" "1" "-o" "Raft/Spec.olean" "Raft/Spec.lean" || exit $?
env LEAN_PATH="$JOB" PATH="$LEAN/bin:/usr/bin:/bin" "$LEAN/bin/lean" "-M" "4096" "-j" "1" "-o" "Raft/Inv.olean" "Raft/Inv.lean" || exit $?
env LEAN_PATH="$JOB" PATH="$LEAN/bin:/usr/bin:/bin" "$LEAN/bin/lean" "-M" "4096" "-j" "1" "-o" "Raft/Controls.olean" "Raft/Controls.lean" || exit $?
env LEAN_PATH="$JOB" PATH="$LEAN/bin:/usr/bin:/bin" "$LEAN/bin/lean" "-M" "4096" "-j" "1" "BadstateAudit.lean" || exit $?
env LEAN_PATH="$JOB" PATH="$LEAN/bin:/usr/bin:/bin" "$LEAN/bin/leanchecker" "Raft.Controls" || exit $?
env LEAN_PATH="$JOB" PATH="$LEAN/bin:/usr/bin:/bin" "sh" "-c" "$LEAN/bin/leanexport Raft.Controls -- Raft.meetingIsNeeded > export.txt" || exit $?
env LEAN_PATH="$JOB" PATH="$LEAN/bin:/usr/bin:/bin" "$LEAN/bin/nanoda_bin" "nanoda.json" || exit $?
