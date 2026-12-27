import sys; sys.path.insert(0,'/home/tmp/claude-5720/s/220923667373/scratchpad/bp2')
from lib import P
p=P(sys.argv[1])
for x in ['rule impRight;','macro "simp-upd";','macro "split-prop";',
    'rule allRight;','rule impRight;']: p.st(x)
p.st('rule impRight;')
N='final<int>(self, de.wiesler.BucketPointers::#num_buckets)'
p.cutlemma('de.wiesler.BucketPointers::bucketStartMonotone(heap, self, b_0 + 1, %s)'%N,
   'Contract_axiom_for_bucketStartMonotone_in_de_wiesler_BucketPointers','Definition_axiom_for_bucketStartMonotone_in_de_wiesler_BucketPointers')
p.apply_where('rule Contract_axiom_for_bucketStart_in_de_wiesler_BucketPointers on="de.wiesler.BucketPointers::bucketStart(self, ?)"',
   '0 <= self.num_buckets & self.num_buckets <= self.num_buckets')
p.implprem('self.num_buckets <= self.num_buckets')
p.st('rule Class_invariant_axiom_for_de_wiesler_BucketPointers occ=0;')
print('andLeft',p.rep('rule andLeft occ=0;'))
p.st('instantiate var=b with="b_0";')
p.implprem('b_0 < self.num_buckets')
p.apply_where('rule Definition_axiom_for_isValidBucketPointer_in_de_wiesler_BucketPointers on="de.wiesler.BucketPointers::isValidBucketPointer(?, self, ?)"', 'bucketStart(self, b_0) <= self.buffer[')
p.st('oss;')
print('wc',p.rep('rule Definition_axiom_for_writtenCountOfBucket_in_de_wiesler_BucketPointers on="de.wiesler.BucketPointers::writtenCountOfBucket(?, self, ?)" occ=0;'))
print('nw',p.rep('rule Definition_axiom_for_nextWriteOf_in_de_wiesler_BucketPointers on="de.wiesler.BucketPointers::nextWriteOf(?, self, ?)" occ=0;'))
for k in range(20):
    try: p.apply_where('rule Definition_axiom_for_bucketStart_in_de_wiesler_BucketPointers on="de.wiesler.BucketPointers::bucketStart(self, ?)"', 'blockAligned(moduloInt(cast<int>(self.bucket_starts[self.num_buckets])))')
    except SystemExit as e: print('bsN done',k,e); break
p.apply_where('rule Contract_axiom_for_blockAligned_in_de_wiesler_Buffers on="de.wiesler.Buffers::blockAligned(?)"', '0 <= moduloInt(cast<int>(self.bucket_starts[self.num_buckets])) &')
print('isBA',p.rep('rule Definition_axiom_for_isBlockAligned_in_de_wiesler_Buffers occ=0;'))
p.st('auto steps=30000;')
print('LEFT',[(g,t[-250:]) for g,t in p.goals()])
p.save('/home/tmp/claude-5720/s/220923667373/scratchpad/bp2/oc_wip.proof')
