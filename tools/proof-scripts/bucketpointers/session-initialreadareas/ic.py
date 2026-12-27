import sys,re; sys.path.insert(0,'/home/tmp/claude-5720/s/220923667373/scratchpad/bx')
from lib import P
p=P(sys.argv[1]); STAGE=sys.argv[2] if len(sys.argv)>2 else 'all'
NUM='final<int>(self, de.wiesler.BucketPointers::#num_buckets)'
FEP='final<int>(self, de.wiesler.BucketPointers::#first_empty_position)'
BS=lambda v:'de.wiesler.BucketPointers::bucketStart(self, %s)'%v
MIN=lambda v:'\\if (%s < %s) \\then (%s) \\else (%s)'%(BS(v),FEP,BS(v),FEP)
CE=lambda a,b,e:'de.wiesler.Functions::countElement(heap, values, %s, %s, %s)'%(a,b,e)
S='\\forall int iv; (0 <= iv & iv <= %s -> \\forall int el; (inRangeInt(el) -> %s = bsum{int b;}(0, iv, de.wiesler.BucketPointers::elementsToReadOfBucketCountElement(heap, self, values, begin, end, b, el))))'%(NUM, CE('begin','addJint(begin, %s)'%MIN('iv'),'el'))
def new(before): return sorted(x for x,_ in p.goals() if x not in before)
for x in ['rule impRight;','macro "simp-upd";']: p.st(x)
p.rep('rule andLeft occ=0;')
p.rep('rule notLeft occ=0;',6)
g0=p.g(); p.st('cut "%s";'%S)
gs=p.goals(); show=[x for x,t in gs if t.startswith('==> \\forall int iv; ( 0 <= iv & iv <= self.num_buckets -> ')][0]; use=[x for x,t in gs if x!=show][0]
# ---- use branch
b0={show}
p.st('rule andRight;',use)
for x in new(b0):
    sc=p.show(x).split('==>')[1]
    if '$inv' in sc and 'forall' not in sc: p.st('auto steps=2000;',x)
g=new(b0)[0]
for r in ['rule allRight;','rule impRight;','rule allRight;','rule impRight;']:
    p.st(r,g); g=new(b0)[0]
p.st('instantiate var=iv with="iv_0" hide;',g)
p.g=lambda: new(b0)[0]
p.implprem('0 <= iv_0', steps='auto steps=3000;')
g=new(b0)[0]
p.st('instantiate var=el with="element_0" hide;',g); g=new(b0)[0]
p.st('rule Contract_axiom_for_countElement_in_de_wiesler_Functions occ=0;',g)
p.implprem('wellFormed(heap)', steps='auto steps=3000;')
p.st('rule Contract_axiom_for_bucketStart_in_de_wiesler_BucketPointers occ=0;',new(b0)[0])
p.implprem('self.$inv', steps='auto steps=3000;')
p.st('auto steps=20000;',new(b0)[0])
for g,t in p.goals(): print('G',g,t[:300])
if new(b0): raise SystemExit('use branch open')
exec(open('/home/tmp/claude-5720/s/220923667373/scratchpad/bx/ic_show.py').read())
p.save('/home/tmp/claude-5720/s/220923667373/scratchpad/bx/ic_wip.proof')
