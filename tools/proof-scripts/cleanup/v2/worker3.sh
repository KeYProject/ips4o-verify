#!/bin/bash
# worker3.sh tag k n base.proof out.proof
N=/home/tmp/claude-5720/s/220923667373/scratchpad/wjE-tmp/n
tag=$1; k=$2; n=$3; base=$4; out=$5
$N/rstart.sh $tag $base x
while ! grep -q READY $N/ro_$tag.txt; do sleep 5; done
cd $N/py; timeout ${TMO:-20000} python3 -I x.py $tag "
exec(open('h.py').read())
gs=sorted(g for g,_ in p.goals())
mine=[g for i,g in enumerate(gs) if i%$n==$k]
for g in mine:
    try:
        left=solve(p,g)
        print('R', g, left, flush=True)
        if left: p.r.raw('PRUNE %d\n'%g)
    except BaseException as e:
        print('ERR', g, e, flush=True)
        try: p.r.raw('PRUNE %d\n'%g)
        except: pass
    p.save('$out')
p.save('$out')
print('DONE')
"
echo QUIT > $N/fifo_$tag
