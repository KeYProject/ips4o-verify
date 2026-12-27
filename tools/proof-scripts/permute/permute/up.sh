#!/bin/bash
# up.sh tag file : start and wait
T=/home/tmp/claude-5720/s/220923667373/scratchpad/w6-permute-tmp
$T/rstart.sh $1 $2 </dev/null >/dev/null 2>&1
for i in $(seq 110); do grep -qE "READY|Caused by" $T/n/ro_$1.txt && break; sleep 1; done; grep REPLAYRES $T/n/ro_$1.txt | head -1
