AL='|de.wiesler.Buffers|\\( 0 <= de.wiesler|bucket_pointers.(last|next)|wellF|bucket_pointers.num'
KB=r'(begin|end|values\.length|moduloInt|inRangeInt|bucket_pointers\.first_empty|bucket_pointers\.num_buckets|bucket_0|result_num_buckets)'
KC=KB+r'|\( 0 <= de\.wiesler\.BucketPointers::bucketStart|bucket_pointers\.(lastReadOf|nextWriteOf|toReadCountOfBucket)\(bucket_0\)|\\if \( bucket_pointers\.nextWriteOf\(bucket_0\)'
def step(p,x,f,keep=KC,steps=3000):
    y=x if f in forms(p,x,'L') else cutar(p,x,f,keep,steps,debug=True)
    if y is None: raise SystemExit('step '+f)
    return y
from lib import _args_of
R0='result_decrement_read'
BF=['inRangeInt(end + begin * -1)',R0+' >= 0','inRangeInt(256 + %s)'%R0,'256 + %s <= end + begin * -1'%R0]
def base(p,x):
    p.r.raw('PRUNE %d'%x)
    "arithmetic facts for all goals after decrement_read"
    x=dfn(p,x,'toReadCountOfBucket','H1')
    x=ctr(p,x,'lastReadOf','HD'); x=ctr(p,x,'lastReadOf','H1'); x=ctr(p,x,'nextWriteOf','H1')
    x=ctr(p,x,'nextWriteOf','HC')
    for f in BF: x=step(p,x,f)
    return x
def expJ(p,x):
    for tn in ['expand_addJint','expand_subJint','expand_mulJint']:
        x=p.appall(x,tn,r'(add|sub|mul)Jint\(.*',40)
    return x
BV=re.compile(r'(?<![\w.])(b|i|element|block|f|o)(?!\w)')
def demod(p,x,keep=KC,rounds=8,only=None,verb=False):
    bad=set()
    for k in range(rounds):
        for _ in range(3):
            y=expJ(p,x)
            if y==x: break
            x=y
        L=[f for f in forms(p,x,'L')+forms(p,x,'R') if not f.startswith('\\forall') and 'anon(' not in f and '\\exists' not in f]
        T=set()
        for f in L:
            if only and not re.search(only,f): continue
            for a in _args_of(f,'moduloInt'):
                a=a.strip()
                if 'Int(' in a or '\\if' in a or BV.search(a) or '<<' in a or a in bad or re.fullmatch(r'-?\d+',a): continue
                T.add(a)
        if not T: break
        have={f[len('inRangeInt('):-1].strip() for f in forms(p,x,'L') if f.startswith('inRangeInt(')}
        n=0
        for a in sorted(T,key=len):
            if a in have: n+=1; continue
            y=cutar(p,x,'inRangeInt(%s)'%a,keep,2500,debug=verb)
            if y is None: bad.add(a); print('  demod bad',a)
            else: x=y; n+=1
        if n==0: break
        for j in range(3):
            y=p.appall(x,'moduloIntFixpoint',r'moduloInt\(.*',60)
            if y==x: break
            x=y
    return x
def nbound(p,x):
    "result_num_buckets <= 512"
    if 'result_num_buckets <= 512' in forms(p,x,'L'): return x
    s,u=cut2(p,x,'result_num_buckets <= 512')
    O={y for y,_ in p.goals()}-{s}
    p.r.raw('HIDE %d L ^(?!bucket_pointers\\.\\$inv$|bucket_pointers\\.num_buckets|wellFormed\\(heap\\)$)'%s); s=p.newgoals(O)[0]
    p.r.raw('HIDE %d R ^(?!result_num_buckets <= 512|bucket_pointers = null)'%s); s=p.newgoals(O)[0]
    s=p.app(s,'Class_invariant_axiom_for_de_wiesler_BucketPointers',r'bucket_pointers\.\$inv',side='L')
    if not p.tryauto(s,1500): sh(p,s); raise SystemExit('nbound')
    return u
def dep1(p,x,sreg,side='R',steps=4000,nth=0,freg='.',name=None,prem=None):
    "dependency contract at subterm sreg; premise by auto; returns use goal"
    name=name or re.search(r'\\\.(\w+)',sreg).group(1)
    O={y for y,_ in p.goals()}-{x}
    out=p.r.raw('DEP %d %s %s ||| %s ||| %d\n'%(x,side,freg,sreg,nth))
    if not any(l=='APPLIED' for l in out): raise SystemExit('dep1 n/a %s %s'%(sreg[:80],[nice(l)[:200] for l in out if l.startswith('DBG')][:4]))
    print('DEPSTEP',nice([l for l in out if l.startswith('DEP step')][0])[:200])
    y=p.newgoals(O)[0]
    p.r.raw('INST %d impLeft L wellFormed\\(.*disjoint.*->.*\\b%s\\(\n'%(y,name)); new=p.newgoals(O)
    if len(new)!=2: p.r.raw('INST %d impLeft L ->.*\\b%s\\(\n'%(y,name)); new=p.newgoals(O)
    if len(new)!=2: raise SystemExit('dep1 impLeft %s'%new)
    s=max(new,key=lambda z:len(p.succ(z))); u=[z for z in new if z!=s][0]
    r=(prem or prem0)(p,s)
    if r is not True: print(nice(forms(p,s,'R')[0])[:1500]); raise SystemExit('dep1 premise open')
    return u
def idx(p,x):
    x=nbound(p,x); x=step(p,x,'inRangeInt(bucket_0 * 2)',KC+'|result_num_buckets'); return step(p,x,'inRangeInt(1 + bucket_0 * 2)')
def fix(p,x,rounds=5):
    for _ in range(rounds):
        y=expJ(p,x); z=p.appall(y,'moduloIntFixpoint',r'moduloInt\(.*',60)
        if z==x: break
        x=z
    return x
def idx(p,x,v='bucket_0'):
    x=nbound(p,x)
    for f in ['%s * 2','1 + %s * 2','2 * %s','2 * %s + 1','%s + 1']:
        f='inRangeInt(%s)'%(f%v)
        if f in forms(p,x,'L'): continue
        x=step(p,x,f,KC+'|result_num_buckets|classifier.num_buckets|0 <= %s|%s'%(v,v))
    return x
def prem0(p,s,steps=4000):
    O={y for y,_ in p.goals()}-{s}
    s=fix(p,s)
    for l in p.andsplit(s):
        if leafk(p,l,KT+AL,2500) or p.tryauto(l,steps): continue
        p.r.raw(r'HIDE %d L (result_decrement_read|bucket_starts|toReadCount|SplitBucket|moduloInt|^\\forall|^\\if|jmod| / )'%l)
        l=[z for z in p.newgoals(O)]
        l=l[0] if len(l)==1 else max(l)
        if not p.tryauto(l,steps): print('  prem open:',nice(forms(p,l,'R')[0])[:600]); return False
    return True
NWC='bucket_pointers.nextWriteOf(bucket_0)@heapAfter_copy_nonoverlapping'
base0=base
def base(p,x):
    x=base0(p,x)
    if not any('nextWriteOf' in f and 'heapAfter_copy' in f for f in forms(p,x,'L')): return x
    for f in [NWC+' >= 0',NWC+' < 256 + '+R0,'inRangeInt(begin + %s)'%NWC]: x=step(p,x,f)
    return x
KT=r'(begin [<>=]|begin \* -1|end [<>=+]|values\.length|inRangeInt|result_decrement_read|256 \+ \(?(begin|result_decr)|bucket_pointers\.nextWriteOf\(bucket_0\) @heapAfter_copy_nonoverlapping [<>]|bucket_0|result_num_buckets [<>])'
BF2=['inRangeInt(begin + %s + 256)'%R0,'inRangeInt(-256 + (begin + (256 + %s)))'%R0,'inRangeInt(begin + %s)'%R0,'inRangeInt(begin + (256 + %s))'%R0,'inRangeInt(256 + (begin + %s))'%R0,'256 + (begin + %s) <= end'%R0]
def stepT(p,x,f,steps=2500):
    if f in forms(p,x,'L'): return x
    y=cutar(p,x,f,KT,steps)
    return y if y else step(p,x,f)
def base(p,x):
    x=base0(p,x)
    for f in BF2: x=stepT(p,x,f)
    if not any('nextWriteOf' in f and 'heapAfter_copy' in f for f in forms(p,x,'L')): return x
    for f in [NWC+' >= 0',NWC+' < 256 + '+R0]: x=step(p,x,f)
    for f in ['inRangeInt(begin + %s)'%NWC]: x=stepT(p,x,f)
    return x
cut_old=cutar
def cutar(p,x,f,keep,steps=3000,debug=False):
    if keep==KC and f.startswith('inRangeInt('):
        y=cut_old(p,x,f,KT,1500)
        if y: return y
    return cut_old(p,x,f,keep,steps,debug)
def leafk(p,l,keep,steps=4000):
    "close leaf after hiding antec formulas not matching keep"
    O={y for y,_ in p.goals()}-{l}
    f=forms(p,l,'R')
    p.r.raw('HIDE %d L ^(?!%s)\n'%(l,keep)); y=p.newgoals(O)
    if p.tryauto(y[0],steps): return True
    p.r.raw('PRUNE %d'%l); return False
def ctk(p,x,tn,sreg,keep,side=None,freg='.',steps=4000):
    "contract axiom; premise split; each leaf: focus with keep, else auto; returns use goal"
    def prem(p,s):
        s0=forms(p,s,'R')[0]
        for l in p.andsplit(s):
            if forms(p,l,'R')[0].startswith('de.wiesler.Buffers::isBlockAligned('):
                O={y for y,_ in p.goals()}-{l}
                y=p.app(l,'Definition_axiom_for_isBlockAligned_in_de_wiesler_Buffers',r'de\.wiesler\.Buffers::isBlockAligned.*',side='R')
                if leafk(p,y,'inRange',500) or leafk(p,y,keep,steps): continue
                p.r.raw('PRUNE %d'%l)
            if not leafk(p,l,keep,steps) and not p.tryauto(l,steps):
                print('  ctk prem open',nice(forms(p,l,'R')[0])[:500]); return False
        return True
    return p.contract(x,tn,sreg,side=side,freg=freg,prem=prem)
def eqs(p,x,freg,sreg,side='L',maxn=12):
    for k in range(maxn):
        y=p.app(x,'applyEq',sreg,side=side,freg=freg,fail=False)
        if y==x: break
        x=y
    return x
def upto(p,x,n):
    "n STEPS, returns single goal (or list)"
    O={y for y,_ in p.goals()}-{x}; p.r.raw('STEPS %d %d\n'%(x,n)); L=p.newgoals(O)
    return L[0] if len(L)==1 else L
def pick(p,x,L,ctxt):
    pass

NEWSK=['']
def sk1(p,x):
    "allRight (+ impRight, andLeft) on succ forall; skolem name in NEWSK[0]"
    O={y for y,_ in p.goals()}-{x}
    t=[f for f in forms(p,x,'R') if f.startswith('\\forall')][0]
    v=re.match(r'\\forall \w+ (\w+);',t).group(1)
    known=set(re.findall(r'\b%s_\d+\b'%v,' '.join(forms(p,x,'L')+forms(p,x,'R'))))
    p.r.raw('INST %d allRight R ^%s\n'%(x,re.escape(t))); y=p.newgoals(O)[0]
    new=set(re.findall(r'\b%s_\d+\b'%v,' '.join(forms(p,y,'R'))))-known
    NEWSK[0]=sorted(new)[0]; print('SK',NEWSK)
    for k in range(3):
        o=p.r.raw('INST %d impRight R \\b%s\\b\n'%(y,NEWSK[0])); y=p.newgoals(O)[0]
        if 'APPLIED' not in o: break
    for k in range(4):
        o=p.r.raw('INST %d andLeft L \\b%s\\b\n'%(y,NEWSK[0])); y=p.newgoals(O)[0]
        if 'APPLIED' not in o: break
    return y
def stepK(p,x,f,keep,steps=3000):
    if f in forms(p,x,'L'): return x
    y=cut_old(p,x,f,keep,steps,debug=True)
    if y is None: raise SystemExit('stepK '+f)
    return y
