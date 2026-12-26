import sys,re; sys.path.insert(0,'/home/tmp/claude-5720/s/220923667373/scratchpad/bx')
from lib import P
p=P(sys.argv[1])
for x in ['rule impRight;','macro "simp-upd";']: p.st(x)
p.rep('rule andLeft occ=0;')
p.rep('rule notLeft occ=0;',6)
B0='de.wiesler.BucketPointers::bucketStart(heap, self, bucket)'
B1='de.wiesler.BucketPointers::bucketStart(heap, self, bucket + 1)'
p.appat('Contract_axiom_for_bucketStart_in_de_wiesler_BucketPointers','R','.','self\\.bucketStart\\(bucket\\)')
p.appat('Contract_axiom_for_bucketStart_in_de_wiesler_BucketPointers','R','.','self\\.bucketStart\\(addJint\\(bucket, 1\\)\\)')
p.cutlemma('de.wiesler.Buffers::isBlockAlignedSub(heap, %s, %s)'%(B1,B0),'Contract_axiom_for_isBlockAlignedSub_in_de_wiesler_Buffers','Definition_axiom_for_isBlockAlignedSub_in_de_wiesler_Buffers', showsteps='auto steps=20000;')
p.st('auto steps=20000;')
for g,t in p.goals(): print('G',g,t[:300])
if not p.goals(): p.save('/home/tmp/claude-5720/s/220923667373/scratchpad/bx/bz_closed.proof')
