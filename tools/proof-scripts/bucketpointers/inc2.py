import sys, re
sys.path.insert(0,'/home/tmp/claude-5720/s/220923667373/scratchpad/bp2')
from drv import R, status
r=R(sys.argv[1] if len(sys.argv)>1 else 'inc')
def D(m): return f'rule Definition_axiom_for_{m}_in_de_wiesler_BucketPointers on="self.{m}(bucket)" occ=0;'
def S(m): return f'rule Definition_axiom_for_{m}_in_de_wiesler_BucketPointers on="de.wiesler.BucketPointers::{m}(store(?, ?, ?, ?), self, bucket)";'
BA1='rule Definition_axiom_for_isBlockAligned_in_de_wiesler_Buffers on="de.wiesler.Buffers::isBlockAligned(256 + self.nextWriteOf(bucket))";'
BA2='rule Definition_axiom_for_isBlockAligned_in_de_wiesler_Buffers on="de.wiesler.Buffers::isBlockAligned(self.nextWriteOf(bucket))";'
def sc(t,g=None):
    out=r.script(t,g); print(g, status(out), flush=True); return out
def body(s):
    # last formula after update block
    i=s.rfind('} ')
    return s[i+2:] if i>=0 else s
def recipe(s):
    post = 'heap:=heap[self.buffer' in s
    b=body(s)
    m=re.match(r'\(?\s*self\.(\w+)\(_bucket\)',b)
    if m and 'heapAfter' not in s:
        meth=m.group(1)
        if meth=='isValidBucketPointer':
            return ['macro "simp-upd";', S(meth) if post else '', 'auto steps=20000;']
        if not post:
            return ['macro "simp-upd";', D(meth), 'auto steps=40000;']
        return ['macro "simp-upd";', S(meth), 'auto steps=40000;']
    return None
done=set()
while True:
    gs=[(g,s) for g,s in r.goals() if g not in done]
    todo=[(g,s,recipe(s)) for g,s in gs]
    todo=[t for t in todo if t[2]]
    if not todo: break
    g,s,rc=todo[-1]
    done.add(g)
    print('RECIPE', g, body(s)[:80])
    sc('\n'.join(x for x in rc if x), g)
# simple ones
for g,s in r.goals():
    if body(s).strip() in ('false',) or 'isBlockAligned( 256' in s:
        pass
print('\n'.join(r.raw('WIDTH 250\nLIST\n')))
