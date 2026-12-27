import sys,re; sys.path.insert(0,'/home/tmp/claude-5720/s/220923667373/scratchpad/bx')
from lib import P
p=P(sys.argv[1])
BA='de.wiesler.Buffers::blockAligned'
V=lambda k:'moduloInt(cast<int>(seqGet<any>(final<Seq>(self, de.wiesler.BucketPointers::#bucket_starts), %s)))'%k
NUM='final<int>(self, de.wiesler.BucketPointers::#num_buckets)'
BAf=lambda t:'%s(%s)'%(BA,t)
MONO=('Contract_axiom_for_blockAlignedMonotone_in_de_wiesler_BucketPointers','Definition_axiom_for_blockAlignedMonotone_in_de_wiesler_BucketPointers')
def esc(t): return re.escape(t)
def pnorm(t):
    for k in ['addJint(bucket, 1)','subJint(bucket, 1)','bucket','final<int>(self, de.wiesler.BucketPointers::#num_buckets)','0']:
        t=t.replace('seqGet<any>(final<Seq>(self, de.wiesler.BucketPointers::#bucket_starts), %s)'%k, 'self.bucket_starts[%s]'%k)
    return re.sub(r'final<\w+>\(self, de\.wiesler\.BucketPointers::#(\w+)\)', r'self.\1', t)
def cutfact(stmt, prove):
    """cut stmt in current goal g (first goal); prove show branch with prove(g) after hiding the postcondition; return use goal"""
    before={g for g,_ in p.goals()}
    g0=p.g()
    p.st('cut "%s";'%stmt, g0)
    new=[(g,t) for g,t in p.goals() if g not in before]
    use=None; sh=None
    key=' '.join(pnorm(stmt).split())[:60]
    shs=[g for g,t in new if key in ' '.join(t.split('==>')[1].split())]
    assert len(shs)==1, (shs, key)
    sh=shs[0]; use=[g for g,_ in new if g!=sh][0]
    p.hide('R', '^\\s*0 <= (de\\.wiesler\\.Buffers::blockAligned\\(|moduloInt\\(cast)', sh)
    sh=[g for g,_ in p.goals() if g not in before and g!=use][0]
    prove(sh, before|{use})
    left=[g for g,_ in p.goals() if g not in before and g!=use]
    if left: raise SystemExit('cutfact open %s for %s'%(left, stmt[:80]))
    return use
def cur(excl): return [g for g,_ in p.goals() if g not in excl][0]
def sortpair(a,b):
    st='0 <= %s & %s <= %s & %s <= %s -> %s <= %s'%(a,a,b,b,NUM,V(a),V(b))
    def pr(g,excl):
        p.st('rule impRight;', g); g=cur(excl)
        p.st('instantiate var=i with="%s" hide;'%a, g); g=cur(excl)
        p.inst('impLeft','L','forall int j',{},g)
        for x in [x for x,_ in p.goals() if x not in excl]:
            if 'forall int j' not in p.show(x).split('==>')[0]: p.st('auto steps=30000;', x)
        g=[x for x,_ in p.goals() if x not in excl and 'forall int j' in p.show(x).split('==>')[0]][0]
        p.st('instantiate var=j with="%s" hide;'%b, g); g=cur(excl)
        p.inst('impLeft','L','^\\s*\\(?\\s*'+re.escape(pnorm(a))+' <= '+re.escape(pnorm(b)),{},g)
        for x in [x for x,_ in p.goals() if x not in excl]: p.st('auto steps=30000;', x)
    if a==b: return cutfact(st, lambda g,excl: p.st('auto steps=3000;',g))
    return cutfact(st, pr)
def bspair(a,b):
    st='0 <= %s & %s <= %s & %s <= %s -> 0 <= %s & %s <= %s & %s <= 2147483392 & %s <= %s & %s <= %s & de.wiesler.Buffers::isBlockAligned(%s) = TRUE & %s <= 2147483392 & %s - %s < 256'%(a,a,b,b,NUM, V(a), V(a),V(b), V(b), BAf(V(a)),BAf(V(b)), V(a),BAf(V(a)), BAf(V(a)), BAf(V(b)), BAf(V(a)), V(a))
    def pr(g,excl):
        p.st('rule impRight;', g)
        for (x,y) in [('0',a),(a,b),(b,NUM)]:
            g=cur(excl); 
            p.g=lambda: cur(excl)
            sortpair(x,y)
        p.g=lambda: cur(excl)
        p.cutlemma('de.wiesler.BucketPointers::blockAlignedMonotone(%s, %s)'%(V(a),V(b)), *MONO, showsteps='auto steps=30000;')
        p.cutlemma('de.wiesler.BucketPointers::blockAlignedMonotone(%s, 2147483392)'%(V(b)), *MONO, showsteps='auto steps=30000;')
        p.cutlemma('de.wiesler.BucketPointers::blockAlignedInRange(%s)'%V(a), 'Contract_axiom_for_blockAlignedInRange_in_de_wiesler_BucketPointers','Definition_axiom_for_blockAlignedInRange_in_de_wiesler_BucketPointers', showsteps='auto steps=30000;')
        p.appat('Contract_axiom_for_blockAligned_in_de_wiesler_Buffers','R','.', esc(pnorm(BAf(V(a)))).replace('\\ ',' ').replace('\\[','\\[\\s*'), cur(excl))
        p.st('auto steps=30000;', cur(excl))
        for x in [x for x,_ in p.goals() if x not in excl]: p.st('auto steps=30000;', x)
    P_g=p.g
    try: return cutfact(st, pr)
    finally: p.g=P_g
# max fact
for x in ['rule impRight;','macro "simp-upd";']: p.st(x)
p.rep('rule andLeft occ=0;')
p.rep('rule notLeft occ=0;',8)
p.st('oss;')
print('POST', p.show(p.g()).split('==>')[1][-300:])
g0=p.g(); p.st('cut "java.lang.Object::$inv(heap, self)";', g0)
for x,t in p.goals():
    if t.strip().startswith('==> self.$inv') or '==> java.lang.Object' in t or t.replace(' ','').endswith('self.$inv'): pass
gs=[x for x,_ in p.goals()]
sh=[x for x in gs if '$inv' in p.show(x).split('==>')[1]]
print('INVCUT', gs, sh)
p.st('auto steps=200;', sh[0])
assert len(p.goals())==1, p.goals()
p.st('rule Class_invariant_axiom_for_de_wiesler_BucketPointers occ=0;')
p.rep('rule andLeft occ=0;')
g0=p.g(); p.st('cut "de.wiesler.Functions::isSortedSeqTransitive(final<Seq>(self, de.wiesler.BucketPointers::#bucket_starts)) = TRUE";', g0)
sh=[x for x,_ in p.goals() if 'isSortedSeqTransitive' in p.show(x).split('==>')[1]]
p.st('auto steps=200;', sh[0])
assert len(p.goals())==1, p.goals()
p.st('rule Definition_axiom_for_isSortedSeqTransitive_in_de_wiesler_Functions occ=0;')
p.st('oss;')
for k in range(4):
    if not p.st('rule Definition_axiom_for_bucketStart_in_de_wiesler_BucketPointers occ=0;', fail=False): break
def prmax(g,excl):
    p.appat('Definition_axiom_for_blockAligned_in_de_wiesler_Buffers','R','.','de\\.wiesler\\.Buffers::blockAligned\\(2147483392\\)', g)
    p.st('auto steps=2000;', cur(excl))
cutfact('%s(2147483392) = 2147483392'%BA, prmax)
print(p.goals())
for a,b in [('bucket',NUM),(NUM,NUM),('bucket','addJint(bucket, 1)'),('subJint(bucket, 1)','bucket')]:
    bspair(a,b)
print('PAIRS DONE', p.goals())
p.st('auto steps=60000;')
for g,t in p.goals():
    p.appat('Class_invariant_axiom_for_de_wiesler_BucketPointers','R','^\\s*self\\.\\$inv\\s*$','self\\.\\$inv', g)
    p.st('auto steps=10000;', max(x for x,_ in p.goals()))
for g,t in list(p.goals()):
    if 'isSortedSeqTransitive' in t.split('==>')[1]:
        p.appat('Definition_axiom_for_isSortedSeqTransitive_in_de_wiesler_Functions','R','.','de\\.wiesler\\.Functions::isSortedSeqTransitive\\(self\\.bucket_starts\\)', g)
        p.st('auto steps=10000;', max(x for x,_ in p.goals()))
print('LEFT', p.goals())
p.save('/home/tmp/claude-5720/s/220923667373/scratchpad/bx/bs_closed.proof')
