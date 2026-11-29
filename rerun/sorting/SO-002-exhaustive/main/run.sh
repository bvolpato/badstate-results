#!/bin/sh
# SO-002 exhaustive: main
# The recorded verdict is: holds.
# Job f02c8299522c5efe4d5d3856b47f41ef1d9635b38e8eb80a0e62e540d16c5c96. Tools: python 3.13.18. See TOOLS.md.
cd "$(dirname "$0")/job" || exit 1
JOB="$PWD"; mkdir -p .tmp .cache
: "${PYTHON:?the directory of python 3.13.18}"
env PYTHONHASHSEED="0" "$PYTHON/bin/python3" "check_sort.py" "--variant=main" "--length=7" "--keys=3" || exit $?
