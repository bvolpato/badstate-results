#!/bin/sh
# BP-003 crash: control:lost-twice
# The recorded verdict is: refuted.
# Job 8b326e57043d14c30026262edcef47e73dc68fd22c43b0e040ab38a820347386. Tools: jre 21.0.13.1+2, tla2tools 1.7.4. See TOOLS.md.
cd "$(dirname "$0")/job" || exit 1
JOB="$PWD"; mkdir -p .tmp .cache
: "${JRE:?the directory of jre 21.0.13.1+2}"
: "${TLA2TOOLS:?the directory of tla2tools 1.7.4}"
env "$JRE/bin/java" "-XX:+UseParallelGC" "-Xmx1024m" "-Djava.io.tmpdir=$JOB/.tmp" "-cp" "$TLA2TOOLS/tla2tools.jar" "tlc2.TLC" "-tool" "-fp" "0" "-metadir" ".states" "-workers" "1" "-config" "QueueTrace.cfg" "QueueTrace.tla" || exit $?
