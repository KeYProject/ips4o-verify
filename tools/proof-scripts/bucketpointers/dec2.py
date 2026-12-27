import sys, re
sys.path.insert(0,'/home/tmp/claude-5720/s/220923667373/scratchpad/bp2')
from drv import R, status
from inc2h import D, S
r=R(sys.argv[1])
def sc(t,g=None):
    out=r.script(t,g); print(g, status(out), flush=True); return out
def body(s):
    i=s.rfind('} ')
    return s[i+2:] if i>=0 else s
def recipe(s):
    post = 'heap:=heap[self.buffer' in s
    b=body(s)
    m=re.match(r'\(?\s*self\.(\w+)\(_bucket\)',b)
    if m and '_bucket:=bucket' in s:
        meth=m.group(1)
        if meth=='isValidBucketPointer':
            return ['macro "simp-upd";', S(meth) if post else '', 'auto steps=20000;']
        return ['macro "simp-upd";', S(meth) if post else D(meth), 'auto steps=40000;']
    if '_bucket:=bucket' in s and not post and ('first_empty_position' in b or '<= self.buffer[mulJint(2, _bucket)]' in b):
        return ['macro "simp-upd";', 'auto steps=40000;']
    return None
done=set()
while True:
    todo=[(g,s,recipe(s)) for g,s in r.goals() if g not in done]
    todo=[t for t in todo if t[2]]
    if not todo: break
    g,s,rc=todo[-1]; done.add(g)
    print('RECIPE', g, body(s)[:70])
    sc('\n'.join(x for x in rc if x), g)
r.raw('SAVE /home/tmp/claude-5720/s/220923667373/scratchpad/bp2/dec_wip.proof\n')
print('\n'.join(r.raw('WIDTH 250\nLIST\n')))
