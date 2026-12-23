import sys; sys.path.insert(0,'/home/tmp/claude-5720/s/220923667373/scratchpad/bp2')
from lib import P
p=P(sys.argv[1])
for x in ['rule impRight;','macro "simp-upd";','macro "split-prop";']: p.st(x)
p.rep('rule Definition_axiom_for_blockAlignedInRange_in_de_wiesler_BucketPointers;',2)
p.rep('rule Definition_axiom_for_blockAligned_in_de_wiesler_Buffers occ=0;',3)
p.st('auto steps=20000;')
print('LEFT',[(g,t[-300:]) for g,t in p.goals()])
p.save('/home/tmp/claude-5720/s/220923667373/scratchpad/bp2/bir_closed.proof')
