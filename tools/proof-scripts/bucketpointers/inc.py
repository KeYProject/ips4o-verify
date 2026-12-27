import sys, re
sys.path.insert(0,'/home/tmp/claude-5720/s/220923667373/scratchpad/bp2')
from drv import R, status
r=R(sys.argv[1] if len(sys.argv)>1 else 'inc')
def D(m): return f'rule Definition_axiom_for_{m}_in_de_wiesler_BucketPointers on="self.{m}(bucket)" occ=0;'
def S(m): return f'rule Definition_axiom_for_{m}_in_de_wiesler_BucketPointers on="de.wiesler.BucketPointers::{m}(store(?, ?, ?, ?), self, bucket)";'
def sc(t,g=None):
    out=r.script(t,g); print(g, status(out), flush=True); return out
# prefix
sc('rule impRight;\nmacro "split-prop";\nrule Class_invariant_axiom_for_de_wiesler_BucketPointers;\nmacro "split-prop";\ncut "self.isValidBucketPointer(bucket) = TRUE";')
gs=r.goals()
show=[g for g,s in gs if s.startswith('==> self.isValidBucketPointer(bucket) = TRUE')][0]
sc('instantiate var=b with="bucket";\nrule impLeft;', show)
for g,s in r.goals():
    if 'self.isValidBucketPointer(bucket) = TRUE' in s.split('{')[0]:
        sc('tryclose steps=300;', g)
gs=r.goals(); assert len(gs)==1, gs
sc('\n'.join([D('isValidBucketPointer'), D('writtenCountOfBucket'), D('nextWriteOf'), 'oss;', 'macro "split-prop";',
   'rule Definition_axiom_for_bucketSize_in_de_wiesler_BucketPointers on="de.wiesler.BucketPointers::bucketSize(self, bucket)" occ=0;',
   'macro "symbex";']))
print(r.raw('SAVE /home/tmp/claude-5720/s/220923667373/scratchpad/bp2/inc_symbex.proof\n'))
