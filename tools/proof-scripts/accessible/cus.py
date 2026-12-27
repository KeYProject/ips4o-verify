import sys,re; sys.path.insert(0,'/home/tmp/claude-5720/s/220923667373/scratchpad/mx')
from lib import P
p=P(sys.argv[1]); out=sys.argv[2]
for x in ['rule impRight;','macro "simp-upd";','macro "split-prop";']: p.st(x)
print(p.rep('rule Definition_axiom_for_cleanedUpSlice_in_de_wiesler_Cleanup occ=0;',4))
print(p.rep('rule Definition_axiom_for_smallBucketIsSorted_in_de_wiesler_Sorter occ=0;',4))
p.st('oss;')
p.strat('CLASS_AXIOM_OPTIONS_KEY','CLASS_AXIOM_OFF')
p.strat('DEP_OPTIONS_KEY','DEP_ON')
p.st('auto steps=20000;')
for g,t in p.goals(): print('LEFT',g,t[:1500])
if p.goals(): print(p.show())
p.save(out)
