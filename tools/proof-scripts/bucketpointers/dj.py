import sys,re; sys.path.insert(0,'/home/tmp/claude-5720/s/220923667373/scratchpad/bp2')
from drv import R,status
r=R(sys.argv[1])
def st(x,g=None):
    g=g or r.goals()[0][0]; out=r.script(x,g); print(x[:100],status(out), flush=True)
    if 'ERR' in str(status(out)): raise SystemExit(r.show(g)[:3000])
    return out
for x in ['rule impRight;','macro "simp-upd";','macro "split-prop";']: st(x)
s=r.show(r.goals()[0][0]); print(s.split('==>')[1][:300])
st('rule allRight;'); st('rule impRight;'); st('macro "split-prop";')
for g,s in r.goals(): print(g, s.split('==>')[1][-200:])
def mono(g, a, b):
    others={x for x,_ in r.goals()}-{g}
    st('cut "de.wiesler.BucketPointers::bucketStartMonotone(heap, self, %s, %s) = TRUE";'%(a,b), g)
    new=[(x,s) for x,s in r.goals() if x not in others]
    show=[x for x,s in new if 'bucketStartMonotone' in s.split('==>')[1]][0]
    use=[x for x,s in new if x!=show][0]
    st('rule Definition_axiom_for_bucketStartMonotone_in_de_wiesler_BucketPointers;', use)
    use=[x for x,s in r.goals() if x not in others and x!=show][0]
    st('auto steps=3000;', use)
    st('rule Contract_axiom_for_bucketStartMonotone_in_de_wiesler_BucketPointers;', show)
    show=[x for x,s in r.goals() if x not in others][0]
    st('auto steps=3000;', show)
for g,s in r.goals():
    suc=s.split('==>')[1]
    if 'bucketStart(self, addJint(b_0, 1))' in suc.replace('\n',''):
        mono(g,'b_0 + 1','bucket')
    else:
        mono(g,'bucket + 1','b_0')
print('LEFT',[(g,s[-200:]) for g,s in r.goals()])
r.raw('SAVE /home/tmp/claude-5720/s/220923667373/scratchpad/bp2/dj_closed.proof\n')
