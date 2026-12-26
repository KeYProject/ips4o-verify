import sys
sys.path.insert(0,'/home/tmp/claude-5720/s/220923667373/scratchpad/cx')
from drv import R, status
r=R(sys.argv[1]); steps=int(sys.argv[2])
def ids(): return set(x for x,_ in r.goals())
print(r.script('macro "simp-upd";\nrule impRight;\nmacro "split-prop";\nmacro "symbex";')[:2],flush=True)
left=[]
for x in sorted(ids()):
    b=ids(); r.script(f'auto steps={steps};',x)
    if (ids()-b) or x in ids(): r.raw(f'PRUNE {x}\n'); left.append(x); print('LEFT',x,flush=True)
    else: print('closed',x,flush=True)
print('left',left)
