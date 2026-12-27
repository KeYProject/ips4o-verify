import sys,re; sys.path.insert(0,'/home/tmp/claude-5720/s/220923667373/scratchpad/bp2')
from drv import R,status
r=R(sys.argv[1])
def st(x,g=None):
    g=g or r.goals()[0][0]; out=r.script(x,g); print(x[:100],status(out), flush=True)
    if 'ERR' in str(status(out)): raise SystemExit(r.show(g)[:3000])
    return out
def rep(x):
    n=0
    while True:
        out=r.script(x,r.goals()[0][0])
        if 'ERR' in str(status(out)): return n
        n+=1
X=lambda v: 'moduloInt((int)final<Seq>(self, de.wiesler.BucketPointers::#bucket_starts)[%s])'%v
BS='de.wiesler.BucketPointers::bucketStart(self, %s)'
def implprem(marker=None):
    if marker:
        g0=r.goals()[0][0]
        for k in range(20):
            out=r.script('rule impLeft occ=%d;'%k,g0)
            if 'ERR' in str(status(out)): raise SystemExit('no impLeft match')
            if any(marker in s.split('==>')[1] for g,s in r.goals()): print(' impLeft occ',k); break
            r.raw('PRUNE %d\n'%g0)
    else:
        st('rule impLeft occ=0;')
    for g,s in r.goals():
        suc=s.split('==>')[1]
        if '& inRangeInt(' in suc or '& inInt(' in suc or '& !self = null' in suc or suc.strip().startswith('self = null, (0') :
            print(' prem', g, status(r.script('auto steps=20000;',g)))
    assert len(r.goals())==1, [x[:150] for _,x in r.goals()]
for x in ['rule impRight;','macro "simp-upd";','macro "split-prop";']: st(x)
for v in ['i','j']:
    st('rule Contract_axiom_for_bucketStart_in_de_wiesler_BucketPointers on="%s" occ=0;'%(BS%v))
    implprem()
st('rule Class_invariant_axiom_for_de_wiesler_BucketPointers occ=0;')
print('andLeft', rep('rule andLeft occ=0;'))
st('rule Definition_axiom_for_isSortedSeqTransitive_in_de_wiesler_Functions;')
st('oss;')
st('instantiate var=i_1 with="i";'); implprem('i < self.bucket_starts.length')
st('instantiate var=j_1 with="j";'); implprem('j < self.bucket_starts.length')
st('cut "de.wiesler.BucketPointers::blockAlignedMonotone(%s, %s) = TRUE";'%(X('i'),X('j')))
gs=r.goals()
show=[g for g,s in gs if s.split('==>')[1].strip().startswith('de.wiesler.BucketPointers::blockAlignedMonotone')][0]
use=[g for g,s in gs if g!=show][0]
st('rule Definition_axiom_for_blockAlignedMonotone_in_de_wiesler_BucketPointers;',use)
def repg(x,excl):
    n=0
    while True:
        g=[a for a,_ in r.goals() if a not in excl][0]
        out=r.script(x,g)
        if 'ERR' in str(status(out)): return n
        n+=1
for v in 'ij':
    print('udef',v,repg('rule Definition_axiom_for_bucketStart_in_de_wiesler_BucketPointers on="%s" occ=0;'%(BS%v),{show}))
use=[g for g,s in r.goals() if g!=show][0]
st('oss;',use)
use=[g for g,s in r.goals() if g!=show][0]
st('rule closeFalse;',use)
assert [g for g,s in r.goals()]==[show], r.goals()
st('rule Contract_axiom_for_blockAlignedMonotone_in_de_wiesler_BucketPointers;')
for v in 'ij':
    print('def',v,rep('rule Definition_axiom_for_bucketStart_in_de_wiesler_BucketPointers on="%s" occ=0;'%(BS%v)))
st('auto steps=30000;')
for g,s in r.goals(): print(g,s[-300:])
r.raw('SAVE /home/tmp/claude-5720/s/220923667373/scratchpad/bp2/bm_7.proof\n')
