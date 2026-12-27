#!/bin/bash
# c.sh tag [timeout]   commands on stdin
o=/home/tmp/claude-5720/s/220923667373/scratchpad/w6-partition-tmp/srv/$1.out; m="##$$$RANDOM"
until grep -q "##READY" $o; do sleep 1; kill -0 $(cat /home/tmp/claude-5720/s/220923667373/scratchpad/w6-partition-tmp/srv/$1.pid) 2>/dev/null || { tail -5 $o; exit 1; }; done
n=$(wc -l < $o); { cat; echo; echo "$m"; } > /home/tmp/claude-5720/s/220923667373/scratchpad/w6-partition-tmp/srv/$1.in
s=0; until tail -n +$((n+1)) $o | grep -qF "$m"; do sleep 0.3; s=$((s+1)); [ $s -gt $(( ${2:-110} * 3 )) ] && { echo "(still running)"; break; }; done
tail -n +$((n+1)) $o | grep -vE "WARN|DEBUG|rigins|$m|INFO|^DIVFIX [0-9]|^MODFIX [0-9]" | cut -c1-1500 | head -${MAXL:-150}
