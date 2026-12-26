T=lambda v:'de.wiesler.BucketPointers::elementsToReadOfBucketCountElement(heap, self, values, begin, end, %s, el_0)'%v
BSUM=lambda hi:'bsum{int b;}(0, %s, %s)'%(hi,T('b'))
def cutg(stmt, proof):
    g=p.g(); bb={x for x,_ in p.goals()}-{g}
    p.st('cut "%s";'%stmt, g)
    nw=[x for x,_ in p.goals() if x not in bb]
    key=re.sub(r'final<\w+>\(self, de\.wiesler\.BucketPointers::#(\w+)\)', r'self.\1', stmt)
    key=re.sub(r'de\.wiesler\.BucketPointers::(\w+)\(heap, self, ', r'self.\1(', key).replace(' ','')
    shs=[x for x in nw if key[:40] in p.show(x).split('==>')[1].replace(' ','').replace('\n','')]
    if len(shs)!=1:
        # fallback: the goal where the cut formula is not in antecedent -> later-numbered? print and abort
        raise SystemExit('cutg cannot identify show %s %s'%(nw,key[:60]))
    sh=shs[0]; use=[x for x in nw if x!=sh][0]
    old=p.g; p.g=lambda: [x for x,_ in p.goals() if x not in bb and x!=use][0]
    proof(sh)
    left=[x for x,_ in p.goals() if x not in bb and x!=use]
    p.g=old
    if left: raise SystemExit('cutg open %s %s'%(left,stmt[:60]))
    return use
def pr_init(g):
    p.appat('Definition_axiom_for_isAtInitialState_in_de_wiesler_BucketPointers','L','.','self\\.isAtInitialState\\(\\)', g)
    p.st('oss;')
    p.st('instantiate var=b with="iv_0" hide;')
    p.st('auto steps=5000;')
cutg('de.wiesler.BucketPointers::isAtInitialBucketState(heap, self, iv_0) = TRUE', pr_init)
p.appat('Definition_axiom_for_isAtInitialBucketState_in_de_wiesler_BucketPointers','L','.','self\\.isAtInitialBucketState\\(iv_0\\)')
p.st('oss;')
p.rep('rule andLeft occ=0;')
print(p.show(p.g())[-3000:])
p.appat('Definition_axiom_for_writtenCountOfBucket_in_de_wiesler_BucketPointers','L','.','self\\.writtenCountOfBucket\\(iv_0\\)')
p.appat('Definition_axiom_for_readIsMaximal_in_de_wiesler_BucketPointers','L','.','de\\.wiesler\\.BucketPointers::readIsMaximal\\(.*')
p.st('oss;')
p.appat('Contract_axiom_for_nextWriteOf_in_de_wiesler_BucketPointers','L','.','self\\.nextWriteOf\\(iv_0\\)')
p.appat('Contract_axiom_for_lastReadOf_in_de_wiesler_BucketPointers','L','.','self\\.lastReadOf\\(iv_0\\)')
p.appat('Contract_axiom_for_bucketStart_in_de_wiesler_BucketPointers','L','.','de\\.wiesler\\.BucketPointers::bucketStart\\(self, iv_0\\)')
p.appat('Contract_axiom_for_bucketStart_in_de_wiesler_BucketPointers','R','.','de\\.wiesler\\.BucketPointers::bucketStart\\(self, iv_0 \\+ 1\\)')
p.appat('bsum_induction_upper','R','.','bsum\\{int b;\\}\\(0, iv_0 \\+ 1, .*\\)')
p.appat('Definition_axiom_for_elementsToReadOfBucketCountClassEq_in_de_wiesler_BucketPointers','R','.','self\\.elementsToReadOfBucketCountClassEq\\(classifier, values, begin, end, iv_0 \\+ 1 - 1, el_0\\)')
b4={x for x,_ in p.goals()}-{p.g()}
p.st('cut "%s < %s";'%(BS('iv_0'),FEP))
cases=[x for x,_ in p.goals() if x not in b4]
key='de.wiesler.BucketPointers::bucketStart(self,iv_0)<self.first_empty_position'
cA=[x for x in cases if key in p.show(x).split('==>')[1].replace(' ','').replace('\n','')][0]
cB=[x for x in cases if x!=cA][0]
LR='de.wiesler.BucketPointers::lastReadOf(heap, self, iv_0)'
NW='de.wiesler.BucketPointers::nextWriteOf(heap, self, iv_0)'
BS0=BS('iv_0'); BS1=BS('iv_0 + 1')
def focus(g):
    p.g=lambda: g
def cutin(g, stmt, steps=30000):
    """cut stmt in goal g; prove show with auto; return use goal"""
    bb={x for x,_ in p.goals()}-{g}
    p.st('cut "%s";'%stmt, g)
    nw=[x for x,_ in p.goals() if x not in bb]
    # show branch: the one whose antecedent does NOT gain the formula -> compare antecedent sizes
    sizes={x:len(p.show(x).split('==>')[0]) for x in nw}
    sh=min(nw,key=lambda x:sizes[x]); use=max(nw,key=lambda x:sizes[x])
    p.hide('R','countClassOfSliceEq|bsum',sh)
    sh=[x for x,_ in p.goals() if x not in bb and x!=use][0]
    p.st('auto steps=%d;'%steps, sh)
    left=[x for x,_ in p.goals() if x not in bb and x!=use]
    if left: raise SystemExit('cutin open %s %s'%(left,stmt[:80]))
    return use
KEEP='^(?!.*(countElement|bsum)).*$'
# ---- case B: bucketStart(iv_0) < fep
FB=' & '.join(['%s = %s'%(NW,BS0), '%s = \\if (%s < %s) \\then (%s) \\else (%s)'%(LR,BS1,FEP,BS1,FEP),
   'inRangeInt(begin + %s)'%BS0, 'inRangeInt(begin + %s)'%LR, 'inRangeInt(begin + \\if (%s < %s) \\then (%s) \\else (%s))'%(BS1,FEP,BS1,FEP), '0 <= %s'%BS0, '%s <= %s'%(BS0,LR)])
g=cutin(cB, FB)
p.rep('rule andLeft occ=0;') if False else None
focus(g)
bb5={x for x,_ in p.goals()}-{g}
p.g=lambda: [x for x,_ in p.goals() if x not in bb5][0]
p.cutlemma('de.wiesler.BucketPointers::countClassOfSliceEqSplit(heap, self, classifier, values, begin, begin + %s, begin + %s, el_0)'%(BS0,LR),'Contract_axiom_for_countClassOfSliceEqSplit_in_de_wiesler_BucketPointers','Definition_axiom_for_countClassOfSliceEqSplit_in_de_wiesler_BucketPointers', showsteps='auto steps=20000;')
g=p.g()
p.hide('L','^(?!.*(countClassOfSliceEq\\(values, begin, begin|0 <= el_0|el_0 <|bsum|inRangeInt\\( ?begin)|\\s*de\\.wiesler\\.BucketPointers::bucketStart\\(self, iv_0\\) < self\\.first_empty_position\\s*$|\\s*iv_0 >= 0\\s*$).*$', g)
g=p.g(); print(p.show(g))
p.st('auto steps=30000;')
for x,t in p.goals():
    if x not in bb5: print('LEFT B',x,t[:300])
# ---- case A: fep <= bucketStart(iv_0)
ITE=lambda v:'\\if (%s < %s) \\then (%s) \\else (%s)'%(BS(v),FEP,BS(v),FEP)
FA=' & '.join(['%s = %s'%(NW,BS0), '%s = %s'%(LR,BS0), '%s = %s'%(ITE('iv_0'),FEP), '%s = %s'%(ITE('iv_0 + 1'),FEP), 'inRangeInt(begin + %s)'%FEP])
g=cutin(cA, FA)
EMP='de.wiesler.Classifier::countClassOfSliceEq(heap, classifier, values, addJint(begin, %s), addJint(begin, %s), el_0)'%(BS0,BS0)
bb6={x for x,_ in p.goals()}-{g}
p.st('cut "%s = 0";'%EMP, g)
nw=[x for x,_ in p.goals() if x not in bb6]
sizes={x:len(p.show(x).split('==>')[0]) for x in nw}
sh=min(nw,key=lambda x:sizes[x]); use=max(nw,key=lambda x:sizes[x])
p.hide('R','bsum',sh)
sh=[x for x,_ in p.goals() if x not in bb6 and x!=use][0]
p.appat('Definition_axiom_for_countClassOfSliceEq_in_de_wiesler_Classifier','R','.','classifier\\.countClassOfSliceEq\\(values, addJint.*', sh)
sh=[x for x,_ in p.goals() if x not in bb6 and x!=use][0]
p.st('auto steps=10000;', sh)
left=[x for x,_ in p.goals() if x not in bb6 and x!=use]
if left: raise SystemExit('empty cut open %s'%left)
p.hide('L','^(?!.*(countClassOfSliceEq\\(values, begin, begin|0 <= el_0|el_0 <|bsum|inRangeInt\\( ?begin|countClassOfSliceEq\\(values, addJint)|\\s*iv_0 >= 0\\s*$).*$', use)
use=[x for x,_ in p.goals() if x not in bb6][0]
print(p.show(use))
p.st('auto steps=30000;', use)
for x,t in p.goals():
    if x not in bb6: print('LEFT A',x,t[:300])
print('ALL LEFT', [x for x,_ in p.goals()])
if not p.goals(): p.save('/home/tmp/claude-5720/s/220923667373/scratchpad/bx/icb_closed.proof')
