#!/bin/sh
# SO-002 exhaustive: control:unstable
# The recorded verdict is: refuted.
# Job 8f166af3f267fea5ba7e935e836faf0497cef04b5bbf3024cc04c3ab7ca52fd0. Tools: python 3.13.18. See TOOLS.md.
cd "$(dirname "$0")/job" || exit 1
JOB="$PWD"; mkdir -p .tmp .cache
: "${PYTHON:?the directory of python 3.13.18}"
env PYTHONHASHSEED="0" "$PYTHON/bin/python3" "check_sort.py" "--variant=unstable" "--length=7" "--keys=3" || exit $?
