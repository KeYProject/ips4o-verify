import sys, re
sys.path.insert(0,'/home/tmp/claude-5720/s/220923667373/scratchpad/bp2')
from drv import R, status
from inc2h import *
r=R(sys.argv[1] if len(sys.argv)>1 else 'inc')
def sc(t,g=None):
    out=r.script(t,g); print(g, status(out), flush=True); return out
gs=r.goals(); assert len(gs)==1
sc('\n'.join(['macro "split-prop";', D('isValidBucketPointer'), D('writtenCountOfBucket'), D('nextWriteOf'), 'oss;', 'macro "split-prop";',
   'rule Definition_axiom_for_bucketSize_in_de_wiesler_BucketPointers on="de.wiesler.BucketPointers::bucketSize(self, bucket)" occ=0;',
   'macro "symbex";']))
r.raw('SAVE /home/tmp/claude-5720/s/220923667373/scratchpad/bp2/incB_symbex.proof\n')
def body(s):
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
        return ['macro "simp-upd";', S(meth) if post else D(meth), 'auto steps=40000;']
    if 'heapAfter' not in s and '<= de.wiesler.BucketPointers::bucketStart(self, addJint(_bucket, 1))' in b:
        return ['macro "simp-upd";', 'auto steps=40000;']
    return None
done=set()
while True:
    todo=[(g,s,recipe(s)) for g,s in r.goals() if g not in done]
    todo=[t for t in todo if t[2]]
    if not todo: break
    g,s,rc=todo[-1]; done.add(g)
    print('RECIPE', g, body(s)[:60])
    sc('\n'.join(x for x in rc if x), g)
for g,s in r.goals():
    if 'isBlockAligned( 256 + self.nextWriteOf(bucket)) = TRUE' in s and '{' not in s:
        sc(BA1+'\n'+BA2+'\nauto steps=20000;', g)
    elif s.endswith('} false') or ('i_arr' in s) or ('write_pos:=' in s) or 'inInt(var_1))' in s:
        sc('auto steps=10000;', g)
r.raw('SAVE /home/tmp/claude-5720/s/220923667373/scratchpad/bp2/incB_wip.proof\n')
print('\n'.join(r.raw('WIDTH 250\nLIST\n')))
