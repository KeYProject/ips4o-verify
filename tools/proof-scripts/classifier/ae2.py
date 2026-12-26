import sys
sys.path.insert(0,'/home/tmp/claude-5720/s/220923667373/scratchpad/cx')
from drv import R, status
r=R(sys.argv[1]); steps=int(sys.argv[2]); gs=[int(x) for x in sys.argv[3:]]
def ids(): return set(x for x,_ in r.goals())
for x in gs:
    b=ids(); r.script(f'auto steps={steps};',x)
    if (ids()-b) or x in ids(): r.raw(f'PRUNE {x}\n'); print('LEFT',x,flush=True)
    else: print('closed',x,flush=True)
