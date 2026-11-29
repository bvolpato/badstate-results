#!/bin/sh
# RF-002 tlc: control:vote-twice
# The recorded verdict is: refuted.
# Job e7bd5f34aff999b1fb6e1076f74ae5f9c8f8bddf618f167fc99a3d8fcc3a48ba. Tools: jre 21.0.13.1+2, tla2tools 1.7.4. See TOOLS.md.
cd "$(dirname "$0")/job" || exit 1
JOB="$PWD"; mkdir -p .tmp .cache
: "${JRE:?the directory of jre 21.0.13.1+2}"
: "${TLA2TOOLS:?the directory of tla2tools 1.7.4}"
env "$JRE/bin/java" "-XX:+UseParallelGC" "-Xmx4000m" "-Djava.io.tmpdir=$JOB/.tmp" "-cp" "$TLA2TOOLS/tla2tools.jar" "tlc2.TLC" "-tool" "-fp" "0" "-metadir" ".states" "-workers" "1" "-config" "Raft.cfg" "Raft.tla" || exit $?
