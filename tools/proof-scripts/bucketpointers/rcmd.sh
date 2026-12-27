#!/bin/bash
# rcmd.sh tag  (script on stdin; or special lines)  waits for END
S=/home/tmp/claude-5720/s/220923667373/scratchpad/bp
tag=$1; f=$S/ro_$tag.txt
n=$(grep -c "^END\|^READY\|^SAVED\|^NO CONTRACT" $f)
{ cat; echo GO; } > $S/fifo_$tag
for i in $(seq 1 ${WAIT:-1500}); do sleep 1; m=$(grep -c "^END\|^READY\|^SAVED\|^NO CONTRACT" $f); [ $m -gt $n ] && break; done
awk -v n=$n 'BEGIN{c=0} /^END|^READY|^SAVED|^NO CONTRACT/{c++; next} c>=n' $f | cut -c${W:-1-300}
