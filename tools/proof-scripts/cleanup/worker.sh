#!/bin/bash
# worker.sh tag k n base.proof out.proof
S=/home/tmp/claude-5720/s/220923667373/scratchpad; N5=$S/wjD-tmp/n5
tag=$1; k=$2; n=$3; base=$4; out=$5; steps=${STEPS:-4000}
$N5/rstart.sh $tag $base x; sleep 60
cd $N5/py; timeout ${TMO:-14000} python3 -I x.py $tag "
p.r.raw('STRAT CLASS_AXIOM_OPTIONS_KEY CLASS_AXIOM_OFF\n')
gs=[g for g,_ in p.goals()]
mine=[g for i,g in enumerate(gs) if i%$n==$k]
for g in mine:
    try:
        if p.relfocus(g, 2500): print('R', g, 'RF', flush=True); continue
        O={x for x,_ in p.goals()}-{g}
        p.safeauto(g, $steps)
        left=[x for x,_ in p.goals() if x not in O]
        for x in left:
            if p.relfocus(x, 2500): left.remove(x) if False else None
        left=[x for x,_ in p.goals() if x not in O]
        print('R', g, 'AUTO', left, flush=True)
    except Exception as e: print('ERR', g, e, flush=True)
    p.save('$out')
p.save('$out')
print('DONE')
"
