#!/bin/bash
# Replay ONE proof: tools/replay/replay.sh <proof>   -> "REPLAY closed 0 | <proof>"
# Run from the repository root. Set TMPD to a directory with space (default: $TMPDIR or /tmp).
f="$1"
r=$(timeout "${TMO:-2400}" java -Djava.io.tmpdir="${TMPD:-${TMPDIR:-/tmp}}" -Dkey.contractOrder="$PWD/contract-order.txt" \
    -jar tools/key-cli-3.1.0-dev.jar replay "$f" 2>&1 | tail -1 | cut -c1-200 | tr '|' '/')
echo "$r | $f"
