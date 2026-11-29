#!/bin/sh
# PX-002 tlc: control:q1-1
# The recorded verdict is: refuted.
# Job ab288fc8a4eb0da2f798a40da4ac8e22a227926992e3b8e9ed0e8e8ae5d16df2. Tools: jre 21.0.13.1+2, tla2tools 1.7.4. See TOOLS.md.
cd "$(dirname "$0")/job" || exit 1
JOB="$PWD"; mkdir -p .tmp .cache
: "${JRE:?the directory of jre 21.0.13.1+2}"
: "${TLA2TOOLS:?the directory of tla2tools 1.7.4}"
env "$JRE/bin/java" "-XX:+UseParallelGC" "-Xmx1024m" "-Djava.io.tmpdir=$JOB/.tmp" "-cp" "$TLA2TOOLS/tla2tools.jar" "tlc2.TLC" "-tool" "-fp" "0" "-metadir" ".states" "-workers" "1" "-config" "Paxos.cfg" "Paxos.tla" || exit $?
