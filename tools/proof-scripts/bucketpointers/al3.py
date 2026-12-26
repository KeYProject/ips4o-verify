import sys; sys.path.insert(0,'/home/tmp/claude-5720/s/220923667373/scratchpad/bp2')
from drv import R,status
r=R('al')
steps=['rule impRight;','macro "simp-upd";','macro "split-prop";',
'rule Definition_axiom_for_alignedBoundariesKeepEnoughSpace_in_de_wiesler_BucketPointers;',
'rule Contract_axiom_for_blockAligned_in_de_wiesler_Buffers on="de.wiesler.Buffers::blockAligned(start)" occ=0;',
'rule Contract_axiom_for_blockAligned_in_de_wiesler_Buffers on="de.wiesler.Buffers::blockAligned(stop)" occ=0;',
'rule Definition_axiom_for_isBlockAligned_in_de_wiesler_Buffers on="de.wiesler.Buffers::isBlockAligned(de.wiesler.Buffers::blockAligned(start))";',
'rule Definition_axiom_for_isBlockAligned_in_de_wiesler_Buffers on="de.wiesler.Buffers::isBlockAligned(de.wiesler.Buffers::blockAligned(stop))";',
'rule Definition_axiom_for_bufferSizeForBucketLen_in_de_wiesler_Buffers;',
'auto steps=30000;']
for st in steps:
    out=r.script(st, r.goals()[0][0]); print(st[:60], status(out))
    if 'ERR' in str(status(out)): print(r.show(r.goals()[0][0])); break
print([g for g,s in r.goals()])
