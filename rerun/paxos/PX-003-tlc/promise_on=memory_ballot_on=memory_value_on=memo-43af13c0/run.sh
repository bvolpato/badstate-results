#!/bin/sh
# PX-003 tlc: promise_on=memory,ballot_on=memory,value_on=memory,proposer_on=memory
# The recorded verdict is: refuted.
# Job a88a01c656b1bcbf8937327d20ec453ead0a16a4c410a4ed452e4f972811edcd. Tools: jre 21.0.13.1+2, tla2tools 1.7.4. See TOOLS.md.
cd "$(dirname "$0")/job" || exit 1
JOB="$PWD"; mkdir -p .tmp .cache
: "${JRE:?the directory of jre 21.0.13.1+2}"
: "${TLA2TOOLS:?the directory of tla2tools 1.7.4}"
env "$JRE/bin/java" "-XX:+UseParallelGC" "-Xmx1024m" "-Djava.io.tmpdir=$JOB/.tmp" "-cp" "$TLA2TOOLS/tla2tools.jar" "tlc2.TLC" "-tool" "-fp" "0" "-metadir" ".states" "-workers" "1" "-config" "Paxos.cfg" "Paxos.tla" || exit $?
