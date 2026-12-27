import sys,re; sys.path.insert(0,'/home/tmp/claude-5720/s/220923667373/scratchpad/bx')
from lib import P
p=P(sys.argv[1]); cfg=sys.argv[2]
B='/home/tmp/claude-5720/s/220923667373/scratchpad/bx/'
A='\\s*@heap\\[anon\\(.*\\)\\]$'
C={
 'ebc':dict(m='elementsToReadOfBucketBlockClassified', args='classifier, values_0, begin, end, bucket', obs=['self\\.nextWriteOf\\(bucket\\)','self\\.lastReadOf\\(bucket\\)'], fin=['classifier\\.isClassifiedBlocksRange\\(.*\\)']),
 'wcl':dict(m='writtenElementsOfBucketClassified', args='classifier, values_0, begin, end, overflow, bucket', obs=['self\\.nextWriteOf\\(bucket\\)','self\\.writtenCountOfBucket\\(bucket\\)'], fin=['classifier\\.isClassOfSlice\\(values_0.*\\)','classifier\\.isClassOfSlice\\(overflow.*\\)']),
 'wec':dict(m='writtenElementsOfBucketCountElement', args='values_0, begin, end, overflow, bucket, element', obs=['self\\.nextWriteOf\\(bucket\\)','self\\.writtenCountOfBucket\\(bucket\\)'], fin=['de\\.wiesler\\.Functions\\.countElement\\(values_0.*\\)','de\\.wiesler\\.Functions\\.countElement\\(overflow.*\\)']),
}[cfg]
p.st('rule impRight;')
p.rep('rule andLeft occ=0;')
p.rep('rule notLeft occ=0;',6)
p.st('macro "simp-upd";')
m=C['m']; a=re.escape(C['args'])
p.appat('Definition_axiom_for_%s_in_de_wiesler_BucketPointers'%m,'R','.','self\\.%s\\(%s\\)%s'%(m,a,A))
p.appat('Definition_axiom_for_%s_in_de_wiesler_BucketPointers'%m,'R','.','self\\.%s\\(%s\\)$'%(m,a))
print(p.show(p.g()).split('==>')[1])
for rnd in range(3):
  for o in C['obs']+C['fin']:
    for k in range(6):
        if not p.depat('R','.',o+A, fail=False): break
        p.implprem('disjoint', steps='auto steps=40000;')
        n=0
        while n<10 and p.appat('applyEq','R','.',o+A, fail=False): n+=1
        if n==0: print('NO REWRITE'); break
p.st('auto steps=40000;')
for g,t in p.goals(): print('LEFT',g,t[:300])
if not p.goals(): p.save(B+cfg+'_closed.proof')
else: p.save(B+cfg+'_wip.proof')
