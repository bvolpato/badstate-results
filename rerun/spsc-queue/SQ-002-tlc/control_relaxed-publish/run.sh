#!/bin/sh
# SQ-002 tlc: control:relaxed-publish
# The recorded verdict is: refuted.
# Job 2648d7909da9a5611ea6c66220037a6d671f610c60edbaedcbd12267e828e4c1. Tools: jre 21.0.13.1+2, tla2tools 1.7.4. See TOOLS.md.
cd "$(dirname "$0")/job" || exit 1
JOB="$PWD"; mkdir -p .tmp .cache
: "${JRE:?the directory of jre 21.0.13.1+2}"
: "${TLA2TOOLS:?the directory of tla2tools 1.7.4}"
env "$JRE/bin/java" "-XX:+UseParallelGC" "-Xmx1024m" "-Djava.io.tmpdir=$JOB/.tmp" "-cp" "$TLA2TOOLS/tla2tools.jar" "tlc2.TLC" "-tool" "-fp" "0" "-metadir" ".states" "-workers" "1" "-config" "Spsc.cfg" "Spsc.tla" || exit $?
