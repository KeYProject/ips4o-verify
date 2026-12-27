import sys; sys.path.insert(0,'/home/tmp/claude-5720/s/220923667373/scratchpad/bp2')
from lib import P
p=P(sys.argv[1])
for x in ['rule impRight;','macro "simp-upd";']: p.st(x)
for m in ['nextWriteOf','lastReadOf']:
    p.apply_where('rule Contract_axiom_for_%s_in_de_wiesler_BucketPointers on="de.wiesler.BucketPointers::%s(?, self, ?)"'%(m,m), '0 <= b & b < self.num_buckets')
    p.implprem('b < self.num_buckets')
p.st('macro "split-prop";')
for g,_ in p.goals(): p.st('auto steps=20000;',g)
print('LEFT',[(g,t[-300:]) for g,t in p.goals()])
p.save('/home/tmp/claude-5720/s/220923667373/scratchpad/bp2/ano_closed.proof')
