#!/bin/bash
# symb.sh out.proof
T=/home/tmp/claude-5720/s/220923667373/scratchpad/wjS2-tmp
$T/rstart.sh sy $T/project-off.key "de.wiesler.Permute[de.wiesler.Permute::swap_block(int,[I,int,int,de.wiesler.Classifier,de.wiesler.BucketPointers,[I,[I,[I)].JML normal_behavior operation contract.0"
for i in $(seq 100); do grep -q -E 'READY|NO CONTRACT' $T/n/ro_sy.txt && break; sleep 3; done
cat > $T/symb_s.py <<EOP
print(p.r.raw('SEL %d\nmacro "symbex";\nGO\n'%p.goals()[0][0])[:2])
print(len(p.goals()))
p.save('$1')
EOP
cd $T/py; python3 -I go.py sy ../symb_s.py | tail -2
echo QUIT > $T/n/fifo_sy
