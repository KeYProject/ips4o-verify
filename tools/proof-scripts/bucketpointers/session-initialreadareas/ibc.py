import sys,re; sys.path.insert(0,'/home/tmp/claude-5720/s/220923667373/scratchpad/bx')
from lib import P
p=P(sys.argv[1])
NW='de.wiesler.BucketPointers::nextWriteOf(heap, self, b_0)'
for x in ['rule impRight;','macro "simp-upd";']: p.st(x)
p.rep('rule andLeft occ=0;')
p.rep('rule notLeft occ=0;',6)
p.st('rule andRight;')
for g,t in p.goals():
    if 'forall' not in t: p.st('auto steps=2000;',g)
p.st('rule allRight;'); p.st('rule impRight;')
p.appat('Definition_axiom_for_elementsToReadOfBucketBlockClassified_in_de_wiesler_BucketPointers','R','.','self\\.elementsToReadOfBucketBlockClassified\\(classifier, values, begin, end, b_0\\)')
p.st('oss;')
p.st('rule impRight;')
p.appat('Definition_axiom_for_isAtInitialState_in_de_wiesler_BucketPointers','L','.','self\\.isAtInitialState\\(\\)')
p.st('oss;')
p.st('instantiate var=b with="b_0" hide;')
p.st('oss;')
print('AFTER INST', [l for l in p.show(p.g()).split('==>')[0].split('\n') if 'isAtInitialBucketState' in l])
p.appat('Definition_axiom_for_isAtInitialBucketState_in_de_wiesler_BucketPointers','L','.','self\\.isAtInitialBucketState\\(b_0\\)')
p.st('oss;')
p.rep('rule andLeft occ=0;')
p.appat('Definition_axiom_for_writtenCountOfBucket_in_de_wiesler_BucketPointers','L','.','self\\.writtenCountOfBucket\\(b_0\\)')
p.appat('Definition_axiom_for_readIsMaximal_in_de_wiesler_BucketPointers','L','.','de\\.wiesler\\.BucketPointers::readIsMaximal\\(.*')
p.st('oss;')
p.appat('Contract_axiom_for_nextWriteOf_in_de_wiesler_BucketPointers','L','.','self\\.nextWriteOf\\(b_0\\)')
p.appat('Contract_axiom_for_lastReadOf_in_de_wiesler_BucketPointers','L','.','self\\.lastReadOf\\(b_0\\)')
p.appat('Contract_axiom_for_bucketStart_in_de_wiesler_BucketPointers','L','.','de\\.wiesler\\.BucketPointers::bucketStart\\(self, b_0\\)')
p.appat('Definition_axiom_for_isClassifiedBlocksRange_in_de_wiesler_Classifier','R','.','classifier\\.isClassifiedBlocksRange\\(.*')
p.st('oss;')
p.st('rule allRight;'); p.st('rule impRight;')
p.appat('Definition_axiom_for_isClassifiedBlocksRange_in_de_wiesler_Classifier','L','.','classifier\\.isClassifiedBlocksRange\\(values, begin, (begin \\+ self\\.first_empty_position|addJint\\(begin, self\\.first_empty_position\\))\\)')
p.st('oss;')
p.st('instantiate var=block with="block_0 + %s / 256" hide;'%'de.wiesler.BucketPointers::bucketStart(self, b_0)')
FEP='final<int>(self, de.wiesler.BucketPointers::#first_empty_position)'
BS0='de.wiesler.BucketPointers::bucketStart(self, b_0)'
def cutx(stmt, showsteps, hideL=None, hideshowL=None):
    g=p.g(); bb={x for x,_ in p.goals()}-{g}
    p.st('cut "%s";'%stmt, g)
    nw=[x for x,_ in p.goals() if x not in bb]
    sizes={x:len(p.show(x).split('==>')[1]) for x in nw}
    sh=max(nw,key=lambda x:sizes[x]) if False else None
    # show branch: the one whose succedent got longer
    use=[x for x in nw if 'isClassifiedBlock(' in p.show(x).split('==>')[1]]
    use=[x for x in use if len(p.show(x).split('==>')[1]) == min(sizes[y] for y in use)][0]
    sh=[x for x in nw if x!=use][0]
    p.hide('R','isClassifiedBlock',sh)
    sh=[x for x,_ in p.goals() if x not in bb and x!=use][0]
    if hideshowL:
        p.hide('L',hideshowL,sh); sh=[x for x,_ in p.goals() if x not in bb and x!=use][0]
    p.st(showsteps, sh)
    left=[(x,t) for x,t in p.goals() if x not in bb and x!=use]
    for x,t in left: print('CUTX OPEN',x,t[:300])
    if left: raise SystemExit('cutx open')
    p.g=lambda: [x for x,_ in p.goals() if x not in bb][0]
FB=' & '.join(['%s = %s'%(NW,BS0), '0 <= %s'%BS0, '0 <= block_0',
  '256 * block_0 + 256 + %s <= %s'%(BS0,FEP), '0 <= begin', 'begin + %s <= 2147483647'%FEP])
NOISE='isClassifiedBlock\\(|isValidBucketPointer|forall|isSortedSeq'
cutx(FB, 'auto steps=60000;', hideshowL=NOISE)
def pr_al(sh):
    p.appat('Definition_axiom_for_isBlockAligned_in_de_wiesler_Buffers','L','.','de\\.wiesler\\.Buffers::isBlockAligned\\(de\\.wiesler\\.BucketPointers::bucketStart\\(self, b_0\\)\\)', sh)
g=p.g(); bb={x for x,_ in p.goals()}-{g}
p.st('cut "%s = (%s / 256) * 256";'%(BS0,BS0), g)
nw=[x for x,_ in p.goals() if x not in bb]
use=[x for x in nw if 'isClassifiedBlock(' in p.show(x).split('==>')[1]]
use=min(use,key=lambda x:len(p.show(x).split('==>')[1]))
sh=[x for x in nw if x!=use][0]
p.hide('R','isClassifiedBlock',sh); sh=[x for x,_ in p.goals() if x not in bb and x!=use][0]
p.hide('L',NOISE,sh); sh=[x for x,_ in p.goals() if x not in bb and x!=use][0]
print('AL L', [l for l in p.show(sh).split('==>')[0].split('\n') if 'isBlockAligned' in l])
pr_al(sh)
sh=[x for x,_ in p.goals() if x not in bb and x!=use][0]
p.st('auto steps=30000;', sh)
left=[(x,t) for x,t in p.goals() if x not in bb and x!=use]
for x,t in left: print('AL OPEN',x,t[:300])
if left: raise SystemExit('al open')
p.g=lambda: [x for x,_ in p.goals() if x not in bb][0]
K='block_0 + %s / 256'%BS0
EQ=' & '.join(['addJint(addJint(begin, %s), mulJint(block_0, 256)) = addJint(begin, mulJint(%s, 256))'%(NW,K),
  'addJint(addJint(begin, %s), mulJint(addJint(block_0, 1), 256)) = addJint(begin, mulJint(addJint(%s, 1), 256))'%(NW,K),
  '0 <= %s'%K, '%s < divJint(subJint(addJint(begin, %s), begin), 256)'%(K,FEP)])
cutx(EQ, 'auto steps=50000;', hideshowL='^(?!.*(nextWriteOf\\(b_0\\) = |bucketStart\\(self, b_0\\) = |<= 2147483647|block_0|0 <= begin|^\\s*begin >= 0)).*$')
g=p.g()
print(p.show(g)[-3000:])
p.st('auto steps=30000;', g)
for g,t in p.goals(): print('LEFT',g,t[:400])
p.save('/home/tmp/claude-5720/s/220923667373/scratchpad/bx/ibc_wip.proof')
if not p.goals(): p.save('/home/tmp/claude-5720/s/220923667373/scratchpad/bx/ibc_closed.proof')
