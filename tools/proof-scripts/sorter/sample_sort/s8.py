def g_final(p,g):
    g=start(p,g)
    for g in split(p,g):
        t=tail(p,g)
        if t.startswith('seqPerm'): x=p.keep(g,L=BASE+r'|^seqPerm\(.*anonOut|^heap',R=r'^seqPerm|values = null'); N=p.auto(x,600)
        elif 'isSortedSlice' in t:
            x,=p.app(g,'Definition_axiom_for_sortednessFromPartitionSorted_in_de_wiesler_Sorter','sortedness',r'de.wiesler.Sorter.sortednessFromPartitionSorted\(.*','L')
            x=p.keep(x,L='isSortedSlice',R='isSortedSlice'); N=p.auto(x,100)
        elif '$inv' in t:
            N=invdep(p,g)
        else: x=p.keep(g,L=BASE+r'|^heap.* = heapAfter_\w+$|created',R=r'forall|created|= null'); N=p.auto(x,3000)
        assert not N, t[:200]
def seqsame(p,g,h):
    """succ seqPerm(S@heapAfter_h, S) with a {}-anonymised heap"""
    x=p.keep(g,L=BASE+'|heapAfter|created',R='seqPerm|null')
    x=unfoldh(p,x,h)
    x,=p.app(x,'selectOfAnon','seqPerm',r'select<any>\(heap\[anon.*')
    return p.auto(x,600)
def g_block1(p,g):
    g=start(p,g)
    for g in split(p,g):
        t=tail(p,g)
        if t.startswith('seqPerm'): N=seqsame(p,g,'createArray')
        elif t.startswith('storage.* '): N=storcap(p,g)
        elif 'cap' in t: N=p.auto(p.keep(g,L=BASE+r'|\$inv|created',R=r'created|null|cap'),3000)
        else: N=p.auto(p.keep(g,L='created',R='created|='),50)
        assert not N, t[:200]
def trans(p,g,a):
    """seqPermTrans on the antecedent formula whose first seqDef uses heap a"""
    x,=p.app(g,'seqPermTrans',r'^seqPerm\(seqDef\{int j;\}\(begin, end, (select<any>\()?'+a,r'seqPerm\(.*',side='L'); return x
def g_fallback(p,g):
    g=start(p,g)
    for g in split(p,g):
        t=tail(p,g)
        if t.startswith('seqPerm'):
            x=p.keep(g,L=BASE+r'|^seqPerm\(|created',R=r'^seqPerm|values = null')
            x=trans(p,x,'heapAfter_fallback_sort'); x=trans(p,x,'heapAfter_partition'); 
            N=p.auto(x,600)
        elif '$inv' in t:
            N=invdep(p,g)
        else: x=p.keep(g,L=BASE+r'|^heap.* = heapAfter_\w+$|created',R=r'forall|created|= null'); N=p.auto(x,3000)
        assert not N, t[:200]
def axpre(p,g,name,cls,srx,side='R',frx='.*'):
    x,=p.app(g,f'Contract_axiom_for_{name}_in_de_wiesler_{cls}',frx,srx,side)
    f=[f for f in p.F(x,'L') if '->' in f and name in f.rsplit('->',1)[1] and 'wellFormed' in f][0]
    return x,'^'+re.escape(f)+'$'
def impl(p,g,rx):
    """impLeft; returns (use, show)"""
    n=len(p.F(g,'R')); N=p.inst(g,'impLeft','L',rx)
    s=[y for y in N if len(p.F(y,'R'))>n]; assert len(s)==1,N
    return [y for y in N if y!=s[0]][0], s[0]
VBS=BASE+r'|isValidBucketStarts|created|^heap.* = heapAfter_\w+$|cap storage\.allArrays|<->'
def g_sorted(p,g):
    g=start(p,g); g=nbfacts(p,g); g,=split(p,g)
    A=r'de.wiesler.Sorter.sortednessFromPartitionSorted\(.*'
    x,rx=axpre(p,g,'sortednessFromPartitionSorted','Sorter',A)
    x=depcl(p,x,'L',r'isValidBucketStarts.*->',r'de.wiesler.Functions.isValidBucketStarts\(.*anonOut\S+',showL=VBS)
    p.pp(x,L='<->|isValid.* = de',w=900)
    u,s=impl(p,x,rx)
    N=p.auto(p.keep(u,L='sortedness',R='sortedness'),50); assert not N
    s=p.hide(s,'R',r'^de.wiesler.Sorter.sortednessFromPartitionSorted')
    for y in split(p,s):
        t=tail(p,y); print('PIECE',t[:120])
        if 'bucketIndexFromOffset' in t:
            y,rx=axpre(p,y,'bucketIndexFromOffset','Sorter',r'de.wiesler.Sorter.bucketIndex.*')
            u,s2=impl(p,y,rx); N=p.auto(p.keep(u,L='bucketIndex',R='bucketIndex'),50); assert not N
            s2=p.hide(s2,'R',r'^de.wiesler.Sorter.bucketIndex'); Y=split(p,s2)
        else: Y=[y]
        for y in Y:
            t=tail(p,y)
            if 'isValidB' in t: y=p.keep(y,L='isValid|<->',R='isValid')
            elif 'allBuckets' in t: y=p.keep(y,L='allBuckets',R='allBuckets')
            elif t.startswith('result_createArray['): y=p.keep(y,L=VBS+r'|^result_createArray\[result|^(end|begin)',R='createArray|null')
            else: y=p.keep(y,L=BASE+'|created',R='.')
            N=p.auto(y,2000)
            for z in N[:1]: p.pp(z,w=500)
            assert not N,t
H1=r'de.wiesler.%s\(.*LOOP_0\S+'
def pieces(p,s):
    for y in split(p,s):
        t=tail(p,y); print('PIECE',t[:140])
        m=re.match(r'de\.wiesler\.(\w+)\.(\w+)\(',t); N=None
        if '$inv' in t: N=invdep(p,y)
        elif m and m.group(2) in('isValidBucketStarts','notAllValuesInOneBucket'):
            nm=m.group(2)
            if any(f==t for f in p.F(y,'L')): u=y
            else: u=depcl(p,y,'R','^'+re.escape(t[:60]),r'de.wiesler.\w+.%s\(.*\S+'%nm,showL=VBS+r'|^result_createArray\[|^quotient_5 (>|<)')
            N=p.auto(p.keep(u,L=nm,R=nm),100)
        elif 'equalityBucketsInRange' in t:
            if '->' in t:
                y=p.keep(y,L=r'^(result_partition.num_buckets|bucket_0) (>=|<=|=)|jmod|quotient_5$|equalityBucketsInRange\(.*LOOP',R='equalityBuckets')
                N=p.auto(y,2000)
            else:
                y,=p.app(y,'Definition_axiom_for_equalityBucketsInRange_in_de_wiesler_Sorter','.*',r'de.wiesler.Sorter.equalityB.*\S+')
                N=p.auto(p.keep(y,L='^quotient_5 (>|<)',R='forall|equality'),1000)
        elif m: N=p.auto(p.keep(y,L=m.group(2),R=m.group(2)),50)
        elif 'disjoint' in t: N=p.auto(p.keep(y,L=VBS,R='disjoint|= null|created|= values|createArray'),2000)
        elif t.startswith('result_createArray['): N=p.auto(p.keep(y,L=VBS+r'|^result_createArray\[|^quotient_5 (>|<)',R='createArray|null'),2000)
        elif t.startswith('measured'): N=p.auto(p.keep(y,L='measured|'+BASE,R='measured'),500)
        elif 'modJint' in t or 'quotient_5' in t: N=p.auto(p.keep(y,L='^(quotient_5) (>=|<=)',R='quotient_5'),2000)
        else: N=p.auto(p.keep(y,L=FRM,R='.'),2000)
        if N:
            print('OPENPIECE',t[:300]); 
            for z in N[:1]: p.pp(z,w=300)
            BADP.append((y,t[:80]))
BADP=[]
def tailq(p,g):
    u,s=p.cut(g,'quotient_5 >= 1 & quotient_5 <= 256')
    s=p.keep(s,L=r'^de.wiesler.Functions.isValidBucketStarts\(.*heapAfter_partition = TRUE|result_createArray.length = 513',R=r'quotient_5 >= 1|createArray = null')
    s,=p.app(s,'Definition_axiom_for_isValidBucketStarts_in_de_wiesler_Functions','.*',r'de.wiesler.Functions.isValidBucketStarts\(.*',side='L')
    assert not p.auto(s,300); g,=p.inst(u,'andLeft','L',r'^quotient_5 >= 1 & '); return g
def g_pre1(p,g):
    g=start(p,g); g=nbfacts(p,g); g=rwall(p,g); pieces(p,g)
def g_pre2(p,g):
    g=start(p,g); g=tailq(p,g); g=rwall(p,g); pieces(p,g)
FRX=r'|\$inv@heapAfter'
def ptrans(p,y):
    x=p.keep(y,L=BASE+r'|^seqPerm\(|created',R=r'^seqPerm|values = null')
    x,=p.app(x,'seqPermTrans',r'^seqPerm\(seqDef\{int j;\}\(begin, end, (select<any>\()?heapAfter_sample_sort_rec',r'seqPerm\(.*',side='L')
    return p.auto(x,600)
def g_post2(p,g):
    g=start(p,g); g=tailq(p,g); g=rwall(p,g)
    for y in split(p,g):
        t=tail(p,y); print('PIECE',t[:140])
        if t.startswith('seqPerm'): N=ptrans(p,y)
        elif 'allBucketsIn' in t: N=p.auto(p.keep(y,L='allBucketsIn',R='allBucketsIn'),50)
        else: N=p.auto(p.keep(y,L=FRM,R=r'forall|created|= null'),4000)
        if N: print('OPENPIECE',t[:300]); p.pp(N[0],w=300); BADP.append((y,t[:80]))
EQB='final<boolean>(result_partition, de.wiesler.PartitionResult::#equal_buckets) = TRUE'
AK=r'^(begin|end|bucket_0|quotient_5|result_partition.num_buckets) (>=|<=) |^result_partition.equal_buckets = TRUE$|^jmod|bucket_0 = quotient_5 \* 2|^result_partition.num_buckets = \d \+ bucket_0$'
def simple(p,y,n=2000,L=AK): return p.auto(p.keep(y,L=L,R='.'),n)
def subst(p,g,l,r,tok,L=AK,n=3000):
    l=re.sub(r'\s+',' ',l)
    f=lambda z: z.replace('result_partition.num_buckets',NB).replace('result_partition.equal_buckets = TRUE',EQB)
    u,s=p.cut(g,f(l)+' = '+f(r)); 
    s=p.keep(s,L=L,R='^'+tok+r'.* = |^result_partition.equal_buckets = TRUE$|^result_partition.num_buckets = 2 \+ bucket_0$')
    N=p.auto(s,n)
    if N: p.pp(N[0]); raise Exception('subst '+l)
    return p.rw(u,'^'+re.sub(r'(\\ )+',r' *',re.escape(l)).replace(r'\(',r'\( ?')+r' = ')
IT=r'moduloInt(bucket_0 + moduloInt(1 + \if (result_partition.equal_buckets = TRUE) \then (1) \else (0)))'
def de(p,y,nm,sides='LR',srx=r'\S+'):
    for sd in sides:
        while True:
            N=p.app(y,f'Definition_axiom_for_{nm[0]}_in_de_wiesler_{nm[1]}','.*',r'de.wiesler.%s.%s\(.*'%(nm[1],nm[0])+srx,side=sd,fail=False)
            if not p.ok: break
            y,=N
    return y
EQI=r'^result_partition.equal_buckets = TRUE -> .*recurse_on'
def skol(p,q,side='R'):
    """allRight + impRight on the quantified succedent formula; returns goal, skolem name"""
    A=' '.join(p.F(q,'R')+p.F(q,'L'))
    q,=p.inst(q,'allRight','R',r'^\\forall int')
    f=[f for f in p.F(q,'R') if '->' in f][0]
    sk=[m.group(0) for m in re.finditer(r'\b[a-z]+_\d+(_\d+)*\b',f) if m.group(0) not in A and m.group(0)!='bucket_0'][0]
    q,=p.inst(q,'impRight','R','->'); print('sk',sk); return q,sk
def arith(p,w,sk,n=3000): return p.auto(p.keep(w,L=AK+r'|(^|[^\[\w])'+sk+r' |modJint|inInt|inRange',R=sk+r'|num_buckets = 2'),n)
def openeq(p,q):
    u,w=impl(p,q,EQI); N=p.auto(p.keep(w,L='^result_partition.equal_buckets = TRUE$',R='equal_b'),20)
    return u,N
def eqsub(p,q):
    q=p.hide(q,'L','LOOP')if any('LOOP' in f for f in p.F(q,'L')) else q
    q,N=openeq(p,q); q=de(p,q,('equalityBucketsInRange','Sorter')); q,=p.rule(q,'oss;'); q,sk=skol(p,q)
    v,=p.inst(q,'allLeft','L',r'^\\forall int b',{'t':sk}); v=p.hide(v,'L',r'^\\forall'); u,w=impl(p,v,r'isEq')
    N+=p.auto(p.keep(u,L='isEq',R='isEq'),30); w=p.hide(w,'R','isEq'); p.pp(w,w=250)
    return N+arith(p,w,sk)
def allext(p,z):
    if any('LOOP' in f for f in p.F(z,'L')): z=p.hide(z,'L','LOOP.*equality|equality.*LOOP')
    z,N=openeq(p,z)
    z=de(p,z,('allBucketsInRangeSorted','Sorter')); z=de(p,z,('equalityBucketsInRange','Sorter'),'L'); z,=p.rule(z,'oss;')
    z,sk=skol(p,z)
    a,b=p.cut(z,f'{sk} <= bucket_0')
    for x,rx in ((a,'isSortedSlice'),(b,'isEqualityBucket')):
        v,=p.inst(x,'allLeft','L',r'^\\forall int b.*'+rx,{'t':sk}); v=p.hide(v,'L',r'^\\forall'); u,w=impl(p,v,rx)
        N+=arith(p,p.hide(w,'R','isSorted'),sk)
        if rx=='isSortedSlice': N+=p.auto(p.keep(u,L=rx,R=rx),30)
        else:
            u=p.keep(u,L=rx,R='isSortedS'); u=de(p,u,('isEqualityBucket','Sorter')); u=de(p,u,('isSortedSlice','Functions')); u,=p.rule(u,'oss;')
            p.pp(u,w=700); M=p.auto(u,3000,prune=True)
            if M:
                u,s2=skol(p,u); v,=p.inst(u,'allLeft','L',r'^\\forall',{'t':s2}); v=p.hide(v,'L',r'^\\forall'); p.pp(v,w=700); M=p.auto(v,5000)
            N+=M
    return N
def g_post1(p,g):
    g=start(p,g); g=nbfacts(p,g); g=rwall(p,g)
    for k,g in enumerate(p.cut(g,EQB)):
        n=2-k; g=subst(p,g,IT,f'{n} + bucket_0','moduloInt')
        for y in split(p,g):
            t=tail(p,y); print('PIECE',n,t[:200]); N=None
            try:
                if t.startswith('seqPerm'): N=ptrans(p,y)
                elif '\\if' in t:
                    nm=re.search(r'\.(\w+)\(',t).group(1)
                    I=t[t.index('\\if'):]; d=0; I=I[:re.search(r'\\else \([^)]*\)',I).end()]
                    if n==2: a,b=p.cut(y,f'{NB} = 2 + bucket_0'); C=[(a,'1 + bucket_0'),(b,'2 + bucket_0')]
                    else: C=[(y,'1 + bucket_0')]
                    for z,rhs in C:
                        z=subst(p,z,I,rhs,r'\\if')
                        if nm=='allBucketsInRangeSorted' and rhs[0]=='2':
                            z=p.keep(z,L=AK+r'|(allBucketsInRangeSorted|equalityBucketsInRange)\(.*recurse_on',R='allBucketsInR|equal_b|= null|num_buckets =')
                            N=(N or [])+allext(p,z); continue
                        else:
                            z=p.keep(z,L=AK+'|'+nm+r'\(.*recurse_on',R=nm+'|equal_b')
                            if nm.startswith('small'): z=de(p,z,(nm,'Sorter'))
                            if nm.startswith('small'): z=de(p,z,('smallBucketIsSorted','Sorter'))
                        N=(N or [])+p.auto(z,5000)
                elif 'equalityBucketsInRange' in t:
                    z=p.keep(y,L=AK+r'|equalityBucketsInRange\(.*recurse_on',R='equal')
                    N=[]
                    if n==1: N=p.auto(z,5000)
                    else:
                        z,=p.app(z,'impRight','.*','.*')
                        for q in split(p,z):
                            t2=tail(p,q)
                            if 'equalityBucketsInRange' not in t2: N+=simple(p,q); continue
                            N+=eqsub(p,q)
                elif 'forall Field' in t: N=p.auto(p.keep(y,L=FRM,R=r'forall|created|= null'),4000)
                elif '$inv' in t: N=p.auto(p.keep(y,L='inv',R='inv'),50)
                else: N=simple(p,y)
            except Exception as e: traceback.print_exc(); N=[y]
            N=[z for z in N if z in p.goals()]
            if N:
                print('OPENPIECE',t[:300]); p.pp(N[0],w=400); BADP.append((N,t[:80]))
