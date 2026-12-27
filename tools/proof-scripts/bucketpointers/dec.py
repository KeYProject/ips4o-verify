import sys, re
sys.path.insert(0,'/home/tmp/claude-5720/s/220923667373/scratchpad/bp2')
from drv import R, status
from inc2h import D, S
r=R(sys.argv[1])
def sc(t,g=None):
    out=r.script(t,g); print(g, status(out), flush=True); return out
sc('rule impRight;\nmacro "split-prop";\ncut "self.isValidBucketPointer(bucket) = TRUE & final<int>(self, de.wiesler.BucketPointers::#num_buckets) <= 512 & 0 <= final<int>(self, de.wiesler.BucketPointers::#num_buckets) & !final<int[]>(self, de.wiesler.BucketPointers::#buffer) = null & 2 * final<int>(self, de.wiesler.BucketPointers::#num_buckets) <= length(final<int[]>(self, de.wiesler.BucketPointers::#buffer))";')
gs=r.goals()
show=[g for g,s in gs if s.startswith('==> self.isValidBucketPointer(bucket) = TRUE &')][0]
sc('rule Class_invariant_axiom_for_de_wiesler_BucketPointers;\nmacro "split-prop";\ninstantiate var=b with="bucket";\nrule impLeft;', show)
for g,s in r.goals():
    if 'self.isValidBucketPointer(bucket) = TRUE &' in s.split('{')[0] or 'inInt(bucket),' in s.split('{')[0]:
        sc('tryclose steps=3000;', g)
gs=r.goals(); assert len(gs)==1, gs
sc('\n'.join(['macro "split-prop";', D('isValidBucketPointer'), D('toReadCountOfBucket'), D('nextWriteOf'), D('nextWriteOf'), D('lastReadOf'), D('lastReadOf'), 'oss;', 'macro "split-prop";', 'macro "symbex";']))
r.raw('SAVE /home/tmp/claude-5720/s/220923667373/scratchpad/bp2/dec_symbex.proof\n')
print('\n'.join(r.raw('WIDTH 250\nLIST\n')))
