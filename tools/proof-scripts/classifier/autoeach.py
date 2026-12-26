import sys
sys.path.insert(0,'/home/tmp/claude-5720/s/220923667373/scratchpad/cx')
from drv import R, status
r=R(sys.argv[1]); steps=int(sys.argv[2]) if len(sys.argv)>2 else 5000
def ids(): return set(x for x,_ in r.goals())
left=[]
for x in sorted(ids()):
    b=ids()
    out=r.script(f'auto steps={steps};',x)
    new=ids()-b
    if new or x in ids():
        r.raw(f'PRUNE {x}\n'); left.append(x); print('LEFT',x,flush=True)
    else: print('closed',x,flush=True)
print('left',left)
