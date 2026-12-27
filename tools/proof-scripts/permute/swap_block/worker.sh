#!/bin/bash
# worker.sh tag base.proof out.proof codefile k n
T=/home/tmp/claude-5720/s/220923667373/scratchpad/wjS2-tmp
tag=$1; base=$2; out=$3; code=$4; k=$5; n=$6
$T/rstart.sh $tag $base x
for i in $(seq 300); do grep -q -E 'READY' $T/n/ro_$tag.txt && break; sleep 3; done
cd $T/py; timeout ${TMO:-20000} python3 -I go2.py $tag "
gs=sorted(g for g,_ in p.goals())
mine=[g for i,g in enumerate(gs) if i%$n==$k] if '${GOALS}'=='' else [int(x) for x in '${GOALS}'.split(',')]
exec(open('$code').read())
p.save('$out')
print('DONE', [g for g,_ in p.goals()])
"
echo QUIT > $T/n/fifo_$tag
