import sys,re; sys.path.insert(0,'/home/tmp/claude-5720/s/220923667373/scratchpad/bx')
from lib import P
p=P(sys.argv[1]); STAGE=sys.argv[2] if len(sys.argv)>2 else 'all'
NUM='final<int>(self, de.wiesler.BucketPointers::#num_buckets)'
FEP='final<int>(self, de.wiesler.BucketPointers::#first_empty_position)'
BS=lambda v:'de.wiesler.BucketPointers::bucketStart(self, %s)'%v
MIN=lambda v:'\\if (%s < %s) \\then (%s) \\else (%s)'%(BS(v),FEP,BS(v),FEP)
CE=lambda a,b,e:'de.wiesler.Classifier::countClassOfSliceEq(heap, classifier, values, %s, %s, %s)'%(a,b,e)
S='\\forall int iv; (0 <= iv & iv <= %s -> \\forall int el; (0 <= el & el < %s -> %s = bsum{int b;}(0, iv, de.wiesler.BucketPointers::elementsToReadOfBucketCountClassEq(heap, self, classifier, values, begin, end, b, el))))'%(NUM, NUM, CE('begin','addJint(begin, %s)'%MIN('iv'),'el'))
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
print('AFTER IMPLPREM', new(b0))
if new(b0):
    g=new(b0)[0]
    p.st('instantiate var=el with="bucket_0" hide;',g); g=new(b0)[0]
    g=new(b0)[0]
    p.st('rule Contract_axiom_for_bucketStart_in_de_wiesler_BucketPointers occ=0;',g)
    CEI=CE('begin','addJint(begin, %s)'%MIN('iv_0'),'bucket_0')
    bb={x for x,_ in p.goals()}-{g}
    p.st('cut "inRangeInt(%s)";'%CEI, g)
    nw=[x for x,_ in p.goals() if x not in bb]
    sh=[x for x in nw if p.show(x).split('==>')[1].strip().startswith('inRangeInt') or '\ninRangeInt' in p.show(x).split('==>')[1] or 'inRangeInt( classifier' in p.show(x).split('==>')[1].replace('\n',' ')]
    print('CUT', nw, sh)
    sh=[x for x in nw if 'inRangeInt' in ''.join(p.show(x).split('==>')[1].split())][0] if not sh else sh[0]
    useg=[x for x in nw if x!=sh][0]
    p.hide('R','^(?!.*(inRangeInt|= null)).*$', sh)
    sh=[x for x,_ in p.goals() if x not in bb and x!=useg][0]
    p.appat('Definition_axiom_for_countClassOfSliceEq_in_de_wiesler_Classifier','R','.','classifier\\.countClassOfSliceEq\\(values, begin, addJint.*', sh)
    sh=[x for x,_ in p.goals() if x not in bb and x!=useg][0]
    p.appat('bsum_num_of_bounds','R','.','bsum\\{int \\w+;\\}\\(begin, .*', sh)
    sh=[x for x,_ in p.goals() if x not in bb and x!=useg][0]
    p.hide('L','^(?!.*(bsum|bucketStart|begin|end|first_empty|iv_0|bucket_starts|inv|wellFormed|created|exactInstance)).*$', sh)
    sh=[x for x,_ in p.goals() if x not in bb and x!=useg][0]
    p.st('auto steps=30000;', sh)
    for x,t in p.goals():
        if x not in bb and x!=useg: print('INRANGE OPEN',x,t[:300])
    p.st('auto steps=20000;',useg)

for g,t in p.goals(): print('G',g,t[:300])
if new(b0): raise SystemExit('use branch open')
exec(open('/home/tmp/claude-5720/s/220923667373/scratchpad/bx/icb_show.py').read())
p.save('/home/tmp/claude-5720/s/220923667373/scratchpad/bx/icb_wip.proof')
