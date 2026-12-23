import sys
sys.path.insert(0,'/home/tmp/claude-5720/s/220923667373/scratchpad/cl2')
from drv import R, status
r=R(sys.argv[1]); g=sys.argv[2]
for c in sys.argv[3:]:
    out=r.script(c+';' if not c.endswith(';') else c, g)
    st=status(out); print(c, st[:2], flush=True)
    if any('ERR' in x for x in out): break
    gl=r.goals()
    if not gl: break
    g=max(int(x) for x,_ in gl)
