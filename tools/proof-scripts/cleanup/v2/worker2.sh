#!/bin/bash
# worker2.sh tag k n base.proof out.proof [steps]
N=/home/tmp/claude-5720/s/220923667373/scratchpad/wjE-tmp/n
tag=$1; k=$2; n=$3; base=$4; out=$5; steps=${6:-20000}
$N/rstart.sh $tag $base x
while ! grep -q READY $N/ro_$tag.txt; do sleep 5; done
cd $N/py; timeout ${TMO:-10000} python3 -I x.py $tag "
gs=sorted(g for g,_ in p.goals())
mine=[g for i,g in enumerate(gs) if i%$n==$k]
for g in mine:
    try:
        if p.relfocus(g, 3000): print('R', g, 'RF', flush=True); continue
        O={x for x,_ in p.goals()}-{g}
        p.safeauto(g, $steps)
        left=[x for x,_ in p.goals() if x not in O]
        print('R', g, 'AUTO', left, flush=True)
        if left: p.r.raw('PRUNE %d\n'%g)
    except Exception as e: print('ERR', g, e, flush=True)
p.save('$out')
print('DONE')
"
echo QUIT > $N/fifo_$tag
