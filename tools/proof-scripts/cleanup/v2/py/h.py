from lem import *
def nx2(p,O): return [x for x,_ in p.goals() if x not in O]
def expandL(p, g, tn, fre, sre, maxn=3):
    O={x for x,_ in p.goals()}-{g}
    for k in range(maxn):
        if not p.appat(tn,'L',fre,sre,g=g,fail=False): break
        g=nx2(p,O)[0]
    return g
def bso(p,g):
    g=expandL(p,g,'Definition_axiom_for_bucketStartsOrdering_in_de_wiesler_Functions',r'bucketStartsOrdering',r'.*bucketStartsOrdering.*',1)
    g=expandL(p,g,'Definition_axiom_for_isValidBucketStarts_in_de_wiesler_Functions',r'isValidBucketStarts',r'.*isValidBucketStarts.*',1)
    return g
def tryclose(p,g,steps=8000):
    O={x for x,_ in p.goals()}-{g}
    p.st('oss;',g,fail=False); g=nx2(p,O)[0] if nx2(p,O) else g
    if p.relfocus(g,4000): return True
    p.safeauto(g,steps)
    if not nx2(p,O): return True
    p.r.raw('PRUNE %d\n'%g); return False
def appall(p, g, tn, sre, maxn=50):
    O={x for x,_ in p.goals()}-{g}
    r=p.r.raw('APPALL %d %s ||| %s ||| %d\n'%(g,tn,sre,maxn))
    print([l for l in r if l.startswith('APPALL')], tn[:60], flush=True)
    new=nx2(p,O)
    return new[0] if new else g
DEFS=[('bucketStartsOrdering','Functions'),('isValidBucketStarts','Functions'),('bufferSizeForBucketLen','Buffers')]
CONTRACTS=[('blockAligned','Buffers'),('bucketStart','BucketPointers'),('nextWriteOf','BucketPointers'),('bufferLen','Buffers'),
           ('writtenCountOfBucket','BucketPointers'),('toReadCountOfBucket','BucketPointers'),('bucketSize','BucketPointers'),('bufferSizeForBucketLen','Buffers')]
def instb(p,g,sk='bucket_0'):
    O={x for x,_ in p.goals()}-{g}
    s=p.show(g).split('==>')[0]
    for rx in [r'bucketStart\(bucket_pointers, b\)', r'toReadCountOfBucket\(b\)']:
        for t in [sk, '1 + '+sk]:
            out=p.r.raw('INST %d allLeft L %s ||| t=%s\n'%(g,rx,t))
            if any('APPLIED'==l.strip() for l in out): g=nx2(p,O)[0]
    return g
def sat(p,g):
    g=instb(p,g)
    for n,c in DEFS: g=appall(p,g,'Definition_axiom_for_%s_in_de_wiesler_%s'%(n,c), r'.*\b%s\(.*'%n, 10)
    for n,c in CONTRACTS: g=appall(p,g,'Contract_axiom_for_%s_in_de_wiesler_%s'%(n,c), r'.*\b%s\(.*'%n, 12)
    return g
def instb(p,g,sk='bucket_0'):
    O={x for x,_ in p.goals()}-{g}
    for rx in [r'bucketStart\(bucket_pointers, b\)', r'toReadCountOfBucket\(b\)']:
        for t in [sk, '1 + '+sk, 'result_num_buckets']:
            out=p.r.raw('INST %d allLeft L %s ||| t=%s\n'%(g,rx,t))
            ok=any('APPLIED'==l.strip() for l in out)
            print('INST',rx[:20],t,ok)
            if ok: g=nx2(p,O)[0]
    return g
def tryclose2(p,g,steps=8000):
    O={x for x,_ in p.goals()}-{g}
    p.r.raw('HIDE %d L .*(\\\\forall|\\\\exists).*\n'%g); g=nx2(p,O)[0]
    p.safeauto(g,steps)
    if not nx2(p,O): return True
    p.r.raw('PRUNE %d\n'%g); return False
def splitR(p,g):
    todo=[g]; leaves=[]
    while todo:
        x=todo.pop()
        O={y for y,_ in p.goals()}-{x}
        out=p.r.script('rule andRight;', x)
        new=nx2(p,O)
        if 'ERR' in str(status(out)) or new==[x] or not new: leaves.append(x); continue
        todo+=new
    return leaves
def solve1(p,g):
    O={x for x,_ in p.goals()}-{g}
    if p.relfocus(g,4000,rounds=1,maxlen=1500): return True
    if p.arithfocus(g,4000,keepR=r'.*'): return True
    if tryclose2(p,g,6000): return True
    return False
def solve(p,g,dosat=True):
    O={x for x,_ in p.goals()}-{g}
    if dosat: g=sat(p,g)
    p.st('oss;',g,fail=False); g=nx2(p,O)[0]
    p.st('macro "nosplit-prop";',g,fail=False); g=nx2(p,O)[0]
    leaves=splitR(p,g)
    res=[]
    for x in leaves:
        res.append(solve1(p,x))
    print('SOLVE', res, nx2(p,O), flush=True)
    return nx2(p,O)
def appallrep(p, g, tn, sre, rounds=120):
    """repeat APPALL until nothing applies (APPALL dedups equal terms, so repeated occurrences need several rounds)"""
    for i in range(rounds):
        O={x for x,_ in p.goals()}-{g}
        r=p.r.raw('APPALL %d %s ||| %s ||| %d\n'%(g,tn,sre,50))
        a=[l for l in r if l.startswith('APPALL')]
        print(a, tn[:40], flush=True)
        new=nx2(p,O)
        if new: g=new[0]
        if not a or a[0].startswith('APPALL 0 '): break
    return g
