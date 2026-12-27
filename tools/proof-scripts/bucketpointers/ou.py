import sys,re; sys.path.insert(0,'/home/tmp/claude-5720/s/220923667373/scratchpad/bp2')
from drv import R,status
r=R(sys.argv[1])
def st(x,g=None):
    g=g or r.goals()[0][0]; out=r.script(x,g); print(x[:100],status(out), flush=True)
    if 'ERR' in str(status(out)): raise SystemExit(r.show(g)[:3000])
    return out
for x in ['rule impRight;','macro "simp-upd";','macro "split-prop";',
  'rule Definition_axiom_for_overflowBucketCharacteristic_in_de_wiesler_BucketPointers;',
  'rule Definition_axiom_for_disjointBucketsLemma_in_de_wiesler_BucketPointers;',
  'oss;']: st(x)
st('rule allRight;'); st('rule impRight;')
st('instantiate var=b with="b_0" occ=1;')
st('instantiate var=b with="b_0" occ=2;')
st('instantiate var=b with="bucket" occ=2;')
st('auto steps=20000;')
print('LEFT',[(g,s[-200:]) for g,s in r.goals()])
r.raw('SAVE /home/tmp/claude-5720/s/220923667373/scratchpad/bp2/ou_wip.proof\n')
