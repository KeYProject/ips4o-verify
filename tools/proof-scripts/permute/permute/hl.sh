#!/bin/bash
# hl.sh "sess:code" ... run in parallel (110s), print filtered
for a in "$@"; do s=${a%%:*}; c=${a#*:}; timeout ${TT:-600} python3 -u go.py $s "exec(open('g2.py').read()+open('g4.py').read())
$c
p.save('/home/tmp/claude-5720/s/220923667373/scratchpad/w6-permute-tmp/out/cur_$s.proof')" > ../out/$s.txt 2>&1 & done; wait
for a in "$@"; do s=${a%%:*}; echo "######## $s"; grep -v 'APPA\|ctr\|^OK\|DEPSTEP' ../out/$s.txt | cut -c1-${WD:-420} | head -${N:-40}; done
