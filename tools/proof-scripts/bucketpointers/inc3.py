import sys
sys.path.insert(0,'/home/tmp/claude-5720/s/220923667373/scratchpad/bp2')
from drv import R, status
from inc2h import *
r=R(sys.argv[1])
def sc(t,g=None):
    out=r.script(t,g); print(g, status(out), flush=True); return out
for g,s in r.goals():
    if 'isBlockAligned( 256 + self.nextWriteOf(bucket)) = TRUE' in s and '{' not in s:
        sc(BA1+'\n'+BA2+'\nauto steps=20000;', g)
    elif s.endswith('} false') or ('i_arr' in s) or ('write_pos:=' in s):
        sc('auto steps=10000;', g)
print('\n'.join(r.raw('WIDTH 250\nLIST\n')))
