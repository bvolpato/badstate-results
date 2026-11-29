#!/bin/sh
# BS-003 z3: control:naive
# The recorded verdict is: refuted.
# Job fe5df30cf51620f26812d44b9e7ba6c2683150133abf6a03ef3a61a6d95f16bc. Tools: z3 5.3.3. See TOOLS.md.
cd "$(dirname "$0")/job" || exit 1
JOB="$PWD"; mkdir -p .tmp .cache
: "${Z3:?the directory of z3 5.3.3}"
env "$Z3/bin/z3" "query.smt2"
