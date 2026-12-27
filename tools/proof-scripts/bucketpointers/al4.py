import sys; sys.path.insert(0,'/home/tmp/claude-5720/s/220923667373/scratchpad/bp2')
from lib import P
p=P(sys.argv[1]); a,b,defn,out=sys.argv[2:6]
for x in ['rule impRight;','macro "simp-upd";','macro "split-prop";',
'rule %s;'%defn,
'rule Contract_axiom_for_blockAligned_in_de_wiesler_Buffers on="de.wiesler.Buffers::blockAligned(%s)" occ=0;'%a,
'rule Contract_axiom_for_blockAligned_in_de_wiesler_Buffers on="de.wiesler.Buffers::blockAligned(%s)" occ=0;'%b,
'rule Definition_axiom_for_isBlockAligned_in_de_wiesler_Buffers on="de.wiesler.Buffers::isBlockAligned(de.wiesler.Buffers::blockAligned(%s))";'%a,
'rule Definition_axiom_for_isBlockAligned_in_de_wiesler_Buffers on="de.wiesler.Buffers::isBlockAligned(de.wiesler.Buffers::blockAligned(%s))";'%b]: p.st(x)
for v in (a,b):
    p.cutlemma('de.wiesler.BucketPointers::blockAlignedInRange(%s)'%v,'Contract_axiom_for_blockAlignedInRange_in_de_wiesler_BucketPointers','Definition_axiom_for_blockAlignedInRange_in_de_wiesler_BucketPointers')
if 'aligned' in out: p.st('rule Definition_axiom_for_bufferSizeForBucketLen_in_de_wiesler_Buffers;')
p.st('auto steps=60000;')
print('LEFT',[(g,t[-300:]) for g,t in p.goals()])
p.save(out)
