#!/bin/sh
# BS-004 z3: control:safe
# The recorded verdict is: holds.
# Job 217d3c15b8186b284b1bf7497c204c5e1651242c5e135b6d787b8e6ed99c8cfb. Tools: z3 5.3.3. See TOOLS.md.
cd "$(dirname "$0")/job" || exit 1
JOB="$PWD"; mkdir -p .tmp .cache
: "${Z3:?the directory of z3 5.3.3}"
env "$Z3/bin/z3" "query.smt2"
