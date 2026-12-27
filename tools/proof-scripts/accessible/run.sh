#!/bin/bash
# run.sh tag loadfile contract script.py [args]
cd /home/tmp/claude-5720/s/220923667373/scratchpad/mx
timeout 3 bash -c "echo QUIT > fifo_$1" 2>/dev/null; sleep 2
./rstart.sh $1 "$2" "$3"
for i in $(seq 1 90); do grep -q "^READY" ro_$1.txt 2>/dev/null && break; sleep 2; done
python3 $4 $1 "${@:5}" > out_$1.txt 2>&1
timeout 3 bash -c "echo QUIT > fifo_$1" 2>/dev/null
grep -v '^ ' out_$1.txt | tail -${N:-25}
