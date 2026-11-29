#!/bin/sh
# SQ-001 tlc: push_load_tail=Relaxed,push_load_head=Acquire,push_store_tail=Release,pop_load_head=Relaxed,pop_load_tail=Acquire,pop_store_head=Release
# The recorded verdict is: holds.
# Job a02890a923fdd9e685f57ef0a40a72172dfd12ec77c50371251fc43a7b7f2be8. Tools: jre 21.0.13.1+2, tla2tools 1.7.4. See TOOLS.md.
cd "$(dirname "$0")/job" || exit 1
JOB="$PWD"; mkdir -p .tmp .cache
: "${JRE:?the directory of jre 21.0.13.1+2}"
: "${TLA2TOOLS:?the directory of tla2tools 1.7.4}"
env "$JRE/bin/java" "-XX:+UseParallelGC" "-Xmx1024m" "-Djava.io.tmpdir=$JOB/.tmp" "-cp" "$TLA2TOOLS/tla2tools.jar" "tlc2.TLC" "-tool" "-fp" "0" "-metadir" ".states" "-workers" "1" "-config" "Spsc.cfg" "Spsc.tla" || exit $?
