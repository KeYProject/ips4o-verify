import sys; sys.path.insert(0,'/home/tmp/claude-5720/s/220923667373/scratchpad/bp2')
from lib import P
p=P(sys.argv[1])
for x in ['rule impRight;','macro "simp-upd";','macro "split-prop";',
  'rule Definition_axiom_for_disjointBucketsLemma_in_de_wiesler_BucketPointers;','oss;',
  'rule allRight;','rule impRight;']: p.st(x)
A=('Contract_axiom_for_bucketAreaNoOverflow_in_de_wiesler_BucketPointers','Definition_axiom_for_bucketAreaNoOverflow_in_de_wiesler_BucketPointers')
p.cutlemma('de.wiesler.BucketPointers::bucketAreaNoOverflow(heap, self, begin, b_0)',*A, showsteps='auto steps=10000;')
p.cutlemma('de.wiesler.BucketPointers::bucketAreaNoOverflow(heap, self, begin, bucket)',*A, showsteps='auto steps=10000;')
p.st('instantiate var=b with="b_0";')
for m in ['nextWriteOf','lastReadOf']:
    p.apply_where('rule Contract_axiom_for_%s_in_de_wiesler_BucketPointers on="de.wiesler.BucketPointers::%s(?, self, ?)"'%(m,m), 'self.%s(b_0) <= de.wiesler.BucketPointers::bucketStart(self, addJint(b_0, 1))'%m)
    p.implprem('b_0 < self.num_buckets')
p.st('auto steps=30000;')
print('LEFT',[(g,t[-300:]) for g,t in p.goals()])
p.save('/home/tmp/claude-5720/s/220923667373/scratchpad/bp2/da_closed.proof')
