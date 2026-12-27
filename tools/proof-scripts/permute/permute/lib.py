import sys,re; sys.path.insert(0,'/home/tmp/claude-5720/s/220923667373/scratchpad/w6-permute-tmp/py')
from drv import R,status
class P:
    def __init__(s,tag): s.r=R(tag); s.focus=None
    def g(s):
        gs=s.r.goals()
        return gs[0][0]
    def st(s,x,g=None,fail=True):
        g=g or s.g(); out=s.r.script(x,g); print(x[:110],status(out), flush=True)
        if fail and 'ERR' in str(status(out)): raise SystemExit(s.r.show(g)[:4000])
        return 'ERR' not in str(status(out))
    def rep(s,x,maxn=50):
        n=0
        while n<maxn and s.st(x,fail=False): n+=1
        return n
    def goals(s): return s.r.goals()
    def show(s,g=None): return s.r.show(g or s.g())
    def cutlemma(s, term, contract, definition, showsteps='auto steps=3000;', usesteps=None):
        """cut term = TRUE; show branch: contract axiom + showsteps; use branch: definition (+oss). Leaves the use branch as single goal."""
        g0=s.g(); others={x for x,_ in s.goals()}-{g0}
        s.st('cut "%s = TRUE";'%term, g0)
        new=[(x,t) for x,t in s.goals() if x not in others]
        name=term.split('(')[0].split('::')[-1]
        show=[x for x,t in new if name in t.split('==>')[1]][0]
        use=[x for x,t in new if x!=show][0]
        s.st('rule %s;'%contract, show)
        sh=[x for x,_ in s.goals() if x not in others and x!=use]
        for x in sh: s.st(showsteps, x)
        left=[x for x,_ in s.goals() if x not in others and x!=use]
        if left: raise SystemExit('cutlemma show open: %s'%left)
        s.st('rule %s;'%definition, use)
        s.st('oss;')
    def implprem(s, marker, steps='auto steps=20000;'):
        g0=s.g(); others={x for x,_ in s.goals()}-{g0}
        for k in range(30):
            out=s.r.script('rule impLeft occ=%d;'%k,g0)
            if 'ERR' in str(status(out)): raise SystemExit('no impLeft match '+marker)
            new=[(x,t) for x,t in s.goals() if x not in others]
            if any(marker in t.split('==>')[1].replace('\n',' ') for x,t in new): break
            s.r.raw('PRUNE %d\n'%g0)
        for x,t in new:
            if marker in t.split('==>')[1].replace('\n',' '): s.st(steps, x)
        left=[x for x,_ in s.goals() if x not in others]
        assert len(left)==1, left
    def save(s,path): s.r.raw('SAVE %s\n'%path)
def _norm(t): return ' '.join(t.split())
def apply_where(p, rule_on, marker, maxocc=40, g0=None):
    """apply rule with occ loop until normalized sequent contains marker (new)."""
    g0=g0 or p.g(); before=_norm(p.show(g0)).count(marker); before_goals={x for x,_ in p.goals()}
    for k in range(0,maxocc):
        out=p.r.script(rule_on+' occ=%d;'%k, g0)
        from drv import status
        if 'ERR' in str(status(out)): raise SystemExit('apply_where: no match for '+marker+' '+str(status(out)))
        new=[x for x,_ in p.goals() if x not in before_goals]
        if any(_norm(p.show(x)).count(marker)>before for x in new): print('  applied occ',k); return new[0]
        p.r.raw('PRUNE %d\n'%g0)
P.apply_where=apply_where
def inst(p, taclet, side, regex, insts, g=None):
    g=g or p.g()
    line='INST %s %s %s %s'%(g,taclet,side,regex)
    if insts: line+=' ||| '+' ;; '.join('%s=%s'%(k,v) for k,v in insts.items())
    out=p.r.raw(line+'\n')
    ok=any('APPLIED'==l.strip() for l in out)
    print('INST',taclet,'APPLIED' if ok else out[:3], flush=True)
    if not ok: raise SystemExit('inst failed')
P.inst=inst
def appat(p, taclet, side, fregex, sregex, g=None, fail=True):
    g=g or p.g()
    out=p.r.raw('APPAT %s %s %s %s ||| %s\n'%(g,taclet,side,fregex,sregex))
    ok=any('APPLIED'==l.strip() for l in out)
    print('APPAT',taclet,'APPLIED' if ok else 'NOT APPLIED', flush=True)
    if not ok and fail: raise SystemExit('appat failed')
    return ok
P.appat=appat
def hide(p, side, regex, g=None):
    g=g or p.g()
    out=p.r.raw('HIDE %s %s %s\n'%(g,side,regex))
    n=[l for l in out if l.startswith('HIDDEN')]
    print('HIDE',side,regex[:40],n, flush=True)
    return p.goals()
P.hide=hide
def _strat(p,k,v):
    r=p.r.raw('STRAT %s %s\n'%(k,v)); print('STRAT',k,v,[l for l in r if 'STRAT' in l]); return r
P.strat=_strat
def _hide_where(p, rulename, pred, maxocc=12):
    g0=p.g()
    for k in range(maxocc):
        out=p.r.script('rule %s occ=%d;'%(rulename,k), g0)
        from drv import status
        if 'ERR' in str(status(out)): raise SystemExit('hide_where: no match '+str(status(out)))
        g=p.g(); s=p.show(g)
        if pred(s): print('  %s occ'%rulename,k); return
        p.r.raw('PRUNE %d\n'%g0)
    raise SystemExit('hide_where failed')
P.hide_where=_hide_where
def dep(p, side, fregex, sregex, nth=0, g=None, fail=True):
    g=g or p.g()
    out=p.r.raw('DEP %s %s %s ||| %s ||| %d\n'%(g,side,fregex,sregex,nth))
    ok=any('APPLIED'==l.strip() for l in out)
    print('DEP', sregex[:50], 'APPLIED' if ok else 'NOT APPLIED', [l for l in out if l.startswith(('DEP','DBG'))][:4], flush=True)
    if not ok and fail: raise SystemExit('dep failed')
    return ok
P.dep=dep
def depuse(p, sregex, steps=10000, nth=0, side='R', freg='.'):
    """apply dependency contract at subterm, impLeft, auto on the show branch; leaves the use goal"""
    g0=p.g(); others={x for x,_ in p.goals()}-{g0}
    p.dep(side, freg, sregex, nth=nth, g=g0)
    g1=[x for x,_ in p.goals() if x not in others][0]
    p.inst('impLeft','L',r'wellFormed\(heap\) & wellFormed\(heap\[anon',{},g=g1)
    new=[x for x,_ in p.goals() if x not in others]
    # show branch: the one whose succedent starts with the precondition (contains 'wellFormed(heap)')
    sh=[x for x in new if 'wellFormed(heap)' in p.show(x).split('==>')[1][:400]]
    use=[x for x in new if x not in sh]
    print('DEPUSE show',sh,'use',use)
    for x in sh:
        p.hide('R', r'^(?!.*wellFormed\(heap\[anon)(?=.*(\\if|isClassOfSlice|countElement|isClassifiedBlocksRange)).*', g=x)
        p.st('auto steps=%d;'%steps, x)
    left=[x for x,_ in p.goals() if x not in others and x not in use]
    if left: print('DEPUSE SHOW OPEN', left)
    return use, left
P.depuse=depuse
def expand(p, g, names, side='LR', maxn=60, freg='.'):
    """apply Definition axioms for names at every occurrence (repeat until none)"""
    n=0; others={x for x,_ in p.goals()}-{g}
    for nm in names:
        tn='Definition_axiom_for_%s_in_de_wiesler_%s'%nm if isinstance(nm,tuple) else 'Definition_axiom_for_%s_in_de_wiesler_BucketPointers'%nm
        short=nm[0] if isinstance(nm,tuple) else nm
        for sd in side:
            k=0
            while k<maxn:
                out=p.r.raw('APPAT %s %s %s %s ||| %s\n'%(g,tn,sd,freg,r'.*\b%s\b.*'%re.escape(short)))
                if not any('APPLIED'==l.strip() for l in out): break
                k+=1; n+=1
                new=[x for x,_ in p.goals() if x not in others]
                assert len(new)==1, new
                g=new[0]
        print('expand',short,'x',k, flush=True)
    return g
P.expand=expand
def cutfacts(p, g, facts, steps=8000, hidegoal=True):
    """cut each fact; prove show branch by auto; continue on use branch. returns use goal"""
    for f in facts:
        others={x for x,_ in p.goals()}-{g}
        p.st('cut "%s";'%f, g)
        new=[x for x,_ in p.goals() if x not in others]
        # use branch has the fact in antecedent: the one with lower serial is usually 'use'?? detect by succedent
        fn=''.join(f.split())
        sh=[x for x in new if fn in ''.join(p.show(x).split('==>')[1].split())]
        if len(sh)!=1: sh=[max(new)]
        use=[x for x in new if x not in sh][0]
        if hidegoal:
            p.hide('R', r'.*( & |@|\\forall|\\exists|\\if).*', g=sh[0])
            sh=[x for x,_ in p.goals() if x not in others and x!=use]
        p.st('auto steps=%d;'%steps, sh[0], fail=False)
        left=[x for x,_ in p.goals() if x not in others and x!=use]
        if left: print('CUTFACT SHOW OPEN', f, left); return None
        g=use
    return g
P.cutfacts=cutfacts
def splitand(p, g, maxn=20):
    todo=[g]; leaves=[]
    while todo:
        x=todo.pop()
        others={y for y,_ in p.goals()}-{x}
        if p.r.script('rule andRight;', x) and 'ERR' not in str(status(p.r.script('', x)) if False else ''):
            pass
        new=[y for y,_ in p.goals() if y not in others]
        if new==[x] or not new: leaves.append(x); continue
        todo+=new
    return leaves
P.splitand=splitand
def forall_from_inv(p, g, invregex, O, steps=10000, pre=None):
    """succedent \\forall b; (P -> Q) ; antecedent inv \\forall b; (P' -> Q'): allRight, impRight, allLeft inv with sk, impLeft (premise by auto), return use goal"""
    others={x for x,_ in p.goals()}-{g}
    p.st('rule allRight;', g); g=[x for x,_ in p.goals() if x not in others][0]
    p.st('rule impRight;', g); g=[x for x,_ in p.goals() if x not in others][0]
    a=' '.join(p.show(g).split('==>')[0].split())
    m=re.match(r'\s*\(?\s*([a-z_0-9]+) >= 0', a) or re.match(r'\s*\(?\s*0 <= ([a-z_0-9]+)', a); sk=m.group(1)
    print('sk',sk)
    p.inst('allLeft','L',invregex,{'t':sk},g=g); g=[x for x,_ in p.goals() if x not in others][0]
    return g, sk
P.forall_from_inv=forall_from_inv
def cutwith(p, g, f, prep, steps=8000):
    """cut f; on show branch hide goal formulas, run prep(p, goal)->goal, auto; return use goal"""
    others={x for x,_ in p.goals()}-{g}
    p.st('cut "%s";'%f, g)
    new=[x for x,_ in p.goals() if x not in others]
    fn=''.join(f.split())
    sh=[x for x in new if fn in ''.join(p.show(x).split('==>')[1].split())]
    if len(sh)!=1: sh=[max(new)]
    use=[x for x in new if x not in sh][0]
    p.hide('R', r'.*( & |@|\\forall|\\exists|\\if).*', g=sh[0])
    s=[x for x,_ in p.goals() if x not in others and x!=use][0]
    s=prep(p, s, others|{use})
    p.st('auto steps=%d;'%steps, s, fail=False)
    left=[x for x,_ in p.goals() if x not in others and x!=use]
    if left: print('CUTWITH SHOW OPEN', f, left); return None
    return use
P.cutwith=cutwith
def prep_contract(name, freg, sreg):
    def f(p, s, others):
        p.appat(name, 'L' if freg.startswith('L:') else 'R', freg[2:], sreg, g=s)
        return [x for x,_ in p.goals() if x not in others][0]
    return f
def safeauto(p, g, n=20000):
    out=p.r.raw('STEPS %d %d\n'%(g,n))
    st=[l for l in out if l.startswith(('STUCK','CRASH','STEPS'))]
    print('SAFEAUTO', g, st[-3:], flush=True)
    return st
P.safeauto=safeauto
def prep_mulcount(p, s, others):
    s=p.cutfacts(s, ['count >= 1'], steps=500)
    p.inst('multiply_inEq1','L',r'^count >= 1$',{'multFac':'step'},g=s)
    return [x for x,_ in p.goals() if x not in others][0]
def prep_mul(regex, fac):
    def f(p, s, others):
        p.inst('multiply_inEq0','L',regex,{'multFac':fac},g=s)
        return [x for x,_ in p.goals() if x not in others][0]
    return f
def inst_all(p, g, regs, steps=4000, extra_t=None):
    O={x for x,_ in p.goals()}-{g}
    p.st('rule allRight;', g); g=[x for x,_ in p.goals() if x not in O][0]
    for k in range(3):
        before=g
        out=p.r.script('rule impRight;', g)
        new=[x for x,_ in p.goals() if x not in O]
        if 'ERR' in str(status(out)) or new==[g]: break
        g=new[0]
    a=' '.join(p.show(g).split('==>')[0].split())
    sk=re.match(r'\s*\(?\s*([a-z_0-9]+) (>=|<)', a).group(1)
    print('sk', sk)
    for r in regs:
        for t in [sk]+(extra_t or []):
            out=p.r.raw('INST %s allLeft L %s ||| t=%s\n'%(g,r,t))
            print('INST', r[:40], t, any('APPLIED'==l.strip() for l in out))
            g=[x for x,_ in p.goals() if x not in O][0]
    p.hide('L', r'^\\forall', g=g); g=[x for x,_ in p.goals() if x not in O][0]
    p.safeauto(g, steps)
    return [x for x,_ in p.goals() if x not in O]
P.inst_all=inst_all
def _args_of(s, fname):
    res=[]; i=0
    while True:
        i=s.find(fname+'(', i)
        if i<0: break
        j=i+len(fname)+1; d=1; k=j
        while k<len(s) and d>0:
            if s[k]=='(': d+=1
            elif s[k]==')': d-=1
            k+=1
        res.append(s[j:k-1]); i=j
    return res
def _divterms(s):
    # ( K + X) / 4294967296  -> returns the inner text
    res=[]
    for m in re.finditer(r'/ 4294967296', s):
        k=m.start()-1
        while k>=0 and s[k]==' ': k-=1
        if s[k]!=')': continue
        d=0; j=k
        while j>=0:
            if s[j]==')': d+=1
            elif s[j]=='(':
                d-=1
                if d==0: break
            j-=1
        res.append(s[j+1:k])
    return res
BAD=('@','<<','heapAfter','\\if','anon','\\forall','\\exists','quotient_','::')
def trycut(p, g, f, steps=3000):
    others={x for x,_ in p.goals()}-{g}
    out=p.r.script('cut "%s";'%f, g)
    new=[x for x,_ in p.goals() if x not in others]
    if 'ERR' in str(status(out)) or len(new)!=2:
        if len(new)>1 or new!=[g]: p.r.raw('PRUNE %d\n'%g)
        return g, False
    fn=''.join(f.split())
    sh=[x for x in new if fn in ''.join(p.show(x).split('==>')[1].split())]
    if len(sh)!=1: sh=[max(new)]
    use=[x for x in new if x not in sh][0]
    p.r.raw('HIDE %s R %s\n'%(sh[0], r'.*( & |@|\\forall|\\exists|\\if).*'))
    s=[x for x,_ in p.goals() if x not in others and x!=use]
    if s:
        p.r.raw('STEPS %d %d\n'%(s[0],steps))
    left=[x for x,_ in p.goals() if x not in others and x!=use]
    if left:
        p.r.raw('PRUNE %d\n'%g); return g, False
    return use, True
P.trycut=trycut
def normod(p, g, steps=3000, rounds=2, extra=()):
    done=set()
    for r in range(rounds):
        s=' '.join(p.show(g).split())
        cands=[]
        for a in _args_of(s,'moduloInt'):
            a=a.strip()
            if any(b in a for b in BAD): continue
            cands.append('moduloInt(%s) = %s'%(a,a))
        for a in _divterms(s):
            a=a.strip()
            if any(b in a for b in BAD): continue
            cands.append('(%s) / 4294967296 = 0'%a)
            cands.append('(%s) / 4294967296 = -1'%a)
        cands=list(extra)+sorted(set(cands), key=len)
        n=0
        for f in cands:
            if f in done: continue
            done.add(f)
            g, ok = p.trycut(g, f, steps)
            if ok: n+=1; print('  NORM+', f[:120], flush=True)
        print('NORMOD round', r, 'added', n, 'goal', g, flush=True)
        if n==0: break
        others={x for x,_ in p.goals()}-{g}
        p.r.raw('STEPS %d 300\n'%g)
        nw=[x for x,_ in p.goals() if x not in others]
        if len(nw)!=1:
            print('NORMOD goal split/closed', nw); return nw
        g=nw[0]
    return g
P.normod=normod
HEAVY_L=r'.*(\\forall|\\exists|@|\\if|<<|\$inv|isClassOf|countElement|written|Sorted|cleanedUp|wellFormed|\.\$created|bsum).*'
def tryclose(p, g, steps=2000, keepR=None, heavyL=HEAVY_L):
    """hide heavy antecedent formulas and all succedent formulas not matching keepR; run STEPS; prune back if not closed"""
    others={x for x,_ in p.goals()}-{g}
    p.r.raw('HIDE %s L %s\n'%(g, heavyL))
    g1=[x for x,_ in p.goals() if x not in others][0]
    if keepR: p.r.raw('HIDE %s R ^(?!%s).*\n'%(g1, keepR))
    else: p.r.raw('HIDE %s R .*( = null| = [a-z_.]+$|<<|@).*\n'%g1)
    g1=[x for x,_ in p.goals() if x not in others][0]
    p.r.raw('STEPS %d %d\n'%(g1,steps))
    left=[x for x,_ in p.goals() if x not in others]
    if left:
        p.r.raw('PRUNE %d\n'%g); return False
    return True
P.tryclose=tryclose
STOP=set('int de wiesler TRUE FALSE null heap true false if then else forall exists boolean length created'.split())
def _toks(f):
    return set(t for t in re.findall(r'[A-Za-z_][A-Za-z_0-9]*', f) if t not in STOP and not t.startswith(('quotient','l_')))
def _split_formulas(side):
    return [' '.join(x.split()) for x in re.split(r',\n (?=\S)', side) if x.strip()]
JUNK=r'binaryAnd|%|jdiv|first_empty_position|bucket_pointers\.bucket_starts|bucket_pointers\.buffer\[|unaryMinusJint|\$inv|wellFormed|<<|@heapAfter|anon_heap'
def relfocus(p, g, steps=3000, rounds=1, maxlen=600, keepR=None, extra_toks=()):
    s=p.show(g); a,b=s.split('==>',1)
    A=_split_formulas(a); B=_split_formulas(b)
    tgt=[f for f in B if not re.match(r'^[\w.\[\]]+ = [\w.\[\]]+$', f)] if not keepR else [f for f in B if re.search(keepR,f)]
    T=set().union(*[_toks(f) for f in tgt]) | set(extra_toks)
    keep=set()
    for r in range(rounds+1):
        new=[f for f in A if f not in keep and len(f)<=maxlen and not re.search(JUNK,f) and (_toks(f)&T)]
        for f in new: keep.add(f)
        if r<rounds:
            for f in new: T|=_toks(f)
    others={x for x,_ in p.goals()}-{g}
    # hide all antecedent formulas whose token set does not intersect T or that are junk/long
    toks='|'.join(sorted(re.escape(t) for t in T)) or 'NOTOKEN'
    p.r.raw('HIDE %s L %s\n'%(g, r'^(?!.*\b(%s)\b).*'%toks))
    g1=[x for x,_ in p.goals() if x not in others][0]
    p.r.raw('HIDE %s L %s\n'%(g1, r'.*(%s).*'%JUNK))
    g1=[x for x,_ in p.goals() if x not in others][0]
    p.r.raw('HIDE %s L ^.{%d,}$\n'%(g1, maxlen))
    g1=[x for x,_ in p.goals() if x not in others][0]
    if keepR: p.r.raw('HIDE %s R ^(?!.*(%s)).*\n'%(g1, keepR))
    else: p.r.raw('HIDE %s R ^[\\w.\\[\\]]+ = [\\w.\\[\\]]+$\n'%g1)
    g1=[x for x,_ in p.goals() if x not in others][0]
    p.r.raw('STEPS %d %d\n'%(g1,steps))
    left=[x for x,_ in p.goals() if x not in others]
    if left:
        p.r.raw('PRUNE %d\n'%g); return False
    return True
P.relfocus=relfocus
def trycut2(p, g, f, steps=3000, rounds=1):
    others={x for x,_ in p.goals()}-{g}
    out=p.r.script('cut "%s";'%f, g)
    new=[x for x,_ in p.goals() if x not in others]
    if 'ERR' in str(status(out)) or len(new)!=2:
        if new!=[g]: p.r.raw('PRUNE %d\n'%g)
        print('TRYCUT parse/err', f[:80], status(out)); return g, False
    fn=''.join(f.split())
    sh=[x for x in new if fn in ''.join(p.show(x).split('==>')[1].split())]
    if len(sh)!=1: sh=[max(new)]
    use=[x for x in new if x not in sh][0]
    ok=p.relfocus(sh[0], steps, rounds=rounds)
    if not ok:
        p.r.raw('PRUNE %d\n'%g); print('TRYCUT fail', f[:100]); return g, False
    print('TRYCUT ok', f[:100])
    return use, True
P.trycut2=trycut2
def arithfocus(p, g, steps=1500, keepR=None, extraJunk=None):
    """hide all non-literal antecedent formulas (->, &, |, quantifiers, ::, method calls, heaps); keep the target"""
    others={x for x,_ in p.goals()}-{g}
    pat=r'.*( -> | & | \| |\\|::|<<|@|\$|\.[a-zA-Z_]+\(|binaryAnd|%|jdiv|quotient|\bl_\d).*'
    if extraJunk: pat=pat[:-3]+'|'+extraJunk+').*'
    p.r.raw('HIDE %s L %s\n'%(g, pat))
    g1=[x for x,_ in p.goals() if x not in others][0]
    if keepR: p.r.raw('HIDE %s R ^(?!.*(%s)).*\n'%(g1, keepR))
    else: p.r.raw('HIDE %s R ^[\\w.\\[\\]]+ = [\\w.\\[\\]]+$\n'%g1)
    g1=[x for x,_ in p.goals() if x not in others][0]
    p.r.raw('STEPS %d %d\n'%(g1,steps))
    left=[x for x,_ in p.goals() if x not in others]
    if left:
        p.r.raw('PRUNE %d\n'%g); return False
    return True
P.arithfocus=arithfocus
def trycut3(p, g, f, steps=1500):
    others={x for x,_ in p.goals()}-{g}
    out=p.r.script('cut "%s";'%f, g)
    new=[x for x,_ in p.goals() if x not in others]
    if 'ERR' in str(status(out)) or len(new)!=2:
        if new!=[g]: p.r.raw('PRUNE %d\n'%g)
        print('TRYCUT parse/err', f[:80], status(out)); return g, False
    fn=''.join(f.split())
    sh=[x for x in new if fn in ''.join(p.show(x).split('==>')[1].split())]
    if len(sh)!=1: sh=[max(new)]
    use=[x for x in new if x not in sh][0]
    ok=p.arithfocus(sh[0], steps, keepR=re.escape(f.split(' ')[0])) or p.relfocus(sh[0], 2500)
    if not ok:
        p.r.raw('PRUNE %d\n'%g); print('TRYCUT fail', f[:100]); return g, False
    print('TRYCUT ok', f[:100])
    return use, True
P.trycut3=trycut3
def focus(p, g, keepL, keepR, steps=1500, prune=True):
    others={x for x,_ in p.goals()}-{g}
    p.r.raw('HIDE %s L ^(?!.*(%s)).*\n'%(g, keepL))
    g1=[x for x,_ in p.goals() if x not in others][0]
    p.r.raw('HIDE %s R ^(?!.*(%s)).*\n'%(g1, keepR))
    g1=[x for x,_ in p.goals() if x not in others][0]
    p.r.raw('STEPS %d %d\n'%(g1,steps))
    left=[x for x,_ in p.goals() if x not in others]
    if left and prune:
        p.r.raw('PRUNE %d\n'%g); return False
    return left if left else True
P.focusk=focus
ARJ=r'( -> | & | \| |\\forall|\\exists|::|<<|quotient|binaryAnd|%|jdiv|\$)'
def focus2(p, g, keepL, keepR, steps=1500, prune=True, protect=None, arith=r'bucket_starts|begin|end|bucket_0|result_'):
    """keep antecedent formulas matching keepL, plus pure arithmetic literals over arith tokens"""
    others={x for x,_ in p.goals()}-{g}
    p.r.raw('HIDE %s L ^(?!.*(%s|%s)).*\n'%(g, keepL, arith))
    g1=[x for x,_ in p.goals() if x not in others][0]
    prot=protect or keepL
    p.r.raw('HIDE %s L ^(?!.*(%s)).*%s.*\n'%(g1, prot, ARJ))
    g1=[x for x,_ in p.goals() if x not in others][0]
    p.r.raw('HIDE %s L ^(?!.*(%s)).*@.*\n'%(g1, prot))
    g1=[x for x,_ in p.goals() if x not in others][0]
    p.r.raw('HIDE %s R ^(?!.*(%s)).*\n'%(g1, keepR))
    g1=[x for x,_ in p.goals() if x not in others][0]
    p.r.raw('STEPS %d %d\n'%(g1,steps))
    left=[x for x,_ in p.goals() if x not in others]
    if left and prune:
        p.r.raw('PRUNE %d\n'%g); return False
    return left if left else True
P.focus2=focus2
LEMMAS={'countElementSplit':('Functions','Functions'),'isClassOfSliceSplit':('Classifier','Classifier'),'isClassOfSliceCopy':('Classifier','Classifier')}
def _target(p,g):
    b=p.show(g).split('==>',1)[1]
    B=_split_formulas(b)
    return [f for f in B if not re.match(r'^[\w.\[\]]+ = [\w.\[\]]+$', f) and not f.startswith('{')]
def eqcuts(p, g, maxn=12):
    """cut addJint(a,b) = a + b and moduloInt(x) = x equalities (proved by arithfocus)"""
    s=' '.join(p.show(g).split())
    cands=[]
    for a in _args_of(s,'addJint'):
        a=a.strip()
        if any(b in a for b in BAD): continue
        # split top-level comma
        d=0
        for i,c in enumerate(a):
            if c=='(' : d+=1
            elif c==')': d-=1
            elif c==',' and d==0:
                x,y=a[:i].strip(),a[i+1:].strip(); cands.append('addJint(%s, %s) = %s + %s'%(x,y,x,y)); break
    for a in _args_of(s,'subJint'):
        a=a.strip()
        if any(b in a for b in BAD): continue
        d=0
        for i,c in enumerate(a):
            if c=='(' : d+=1
            elif c==')': d-=1
            elif c==',' and d==0:
                x,y=a[:i].strip(),a[i+1:].strip(); cands.append('subJint(%s, %s) = %s - (%s)'%(x,y,x,y)); break
    for a in _args_of(s,'moduloInt'):
        a=a.strip()
        if any(b in a for b in BAD): continue
        cands.append('moduloInt(%s) = %s'%(a,a))
    cands=sorted(set(cands), key=len)[:maxn]
    n=0
    for f in cands:
        g,ok=p.trycut3(g,f)
        n+=ok
    return g, n
P.eqcuts=eqcuts
def lemma_close(p, g, name):
    """target contains name(...) = TRUE; apply contract axiom, impLeft; prove precondition by arith"""
    cls,_=LEMMAS[name]
    others={x for x,_ in p.goals()}-{g}
    ok=p.appat('Contract_axiom_for_%s_in_de_wiesler_%s'%(name,cls),'R','.*%s.*'%name, r'.*\b%s\(.*'%name, g=g, fail=False)
    if not ok: return False
    g1=[x for x,_ in p.goals() if x not in others][0]
    print(' '.join(p.show(g1).split('==>')[0].split())[:300])
    return g1
P.lemma_close=lemma_close
def andsplit(p, g, maxn=200):
    O={x for x,_ in p.goals()}-{g}
    todo=[g]; leaves=[]
    while todo:
        x=todo.pop()
        out=p.r.raw('APPAT %d andRight R .* ||| .*\n'%x)
        if not any('APPLIED'==l.strip() for l in out): leaves.append(x); continue
        new=[y for y,_ in p.goals() if y not in O and y not in todo and y not in leaves]
        todo+=new
    return leaves
P.andsplit=andsplit
def newgoals(p, O): return [x for x,_ in p.goals() if x not in O]
P.newgoals=newgoals
def succ(p,g):
    return ' '.join(p.show(g).split('==>')[1].split())
P.succ=succ
def tryauto(p, g, n=3000):
    O={x for x,_ in p.goals()}
    if g not in O: raise SystemExit('tryauto: no goal %s'%g)
    O=O-{g}
    p.r.raw('STEPS %d %d\n'%(g,n))
    left=p.newgoals(O)
    if left: p.r.raw('PRUNE %d\n'%g); return False
    return True
P.tryauto=tryauto
def instforall(p, g, regs, sk=None, hideall=True, steps=5000):
    """succ \\forall: allRight, impRight; allLeft each regex with sk; hide \\forall; andsplit; tryauto each. returns open leaves"""
    O={x for x,_ in p.goals()}-{g}
    p.st('rule allRight;', g); g=p.newgoals(O)[0]
    p.st('rule impRight;', g); g=p.newgoals(O)[0]
    if sk is None:
        a=' '.join(p.show(g).split('==>')[0].split())
        sk=re.match(r'\s*\(?\s*(?:0 <= )?([a-z_0-9]+)', a).group(1)
    for r in regs:
        p.inst('allLeft','L',r,{'t':sk},g=g); g=p.newgoals(O)[0]
    if hideall: p.hide('L', r'^\\forall', g=g); g=p.newgoals(O)[0]
    L=p.andsplit(g)
    return [x for x in L if not p.tryauto(x, steps)]
P.instforall=instforall
def foralls(p, g, n=220):
    a=p.show(g).split('==>')[0]
    out=[]
    for f in _split_formulas(a):
        if f.startswith('\\forall'): out.append(f)
    return out
P.foralls=foralls
def install(p, g, steps=5000, varre=None, extra=()):
    """succ has \\forall int V; ... : allRight, impRight*, allLeftHide every antecedent \\forall int V with sk; andsplit; tryauto. returns open leaves"""
    O={x for x,_ in p.goals()}-{g}
    sc=p.succ(g)
    m=re.search(r'\\forall int (\w+);', sc); v=varre or m.group(1)
    p.st('rule allRight;', g); g=p.newgoals(O)[0]
    for k in range(3):
        out=p.r.script('rule impRight;', g); nw=p.newgoals(O)
        if 'ERR' in str(status(out)) or nw==[g]: break
        g=nw[0]
    a=' '.join(p.show(g).split('==>')[0].split())
    m=re.match(r'\s*\(?\s*inRangeInt\((\w+)\)', a) or re.match(r'\s*\(?\s*(?:0 <= )?([a-z_0-9]+)', a)
    sk=m.group(1); print('SK', sk)
    for k in range(20):
        out=p.r.raw('INST %s allLeftHide L ^\\\\forall int %s; ||| t=%s\n'%(g,v,sk))
        if not any('APPLIED'==l.strip() for l in out): break
        g=p.newgoals(O)[0]
    for e in extra:
        g=e(p,g,sk,O)
    p.hide('L', r'^\\forall', g=g); g=p.newgoals(O)[0]
    L=p.andsplit(g)
    return [x for x in L if not p.tryauto(x, steps)]
P.install=install
def rangecut(p, g, term, tn, steps=3000):
    """cut inRangeInt(term); show: definition axiom tn at term, auto. returns use goal or None"""
    O={x for x,_ in p.goals()}-{g}
    out=p.r.script('cut "inRangeInt(%s)";'%term, g)
    new=p.newgoals(O)
    if 'ERR' in str(status(out)) or len(new)!=2: print('RANGECUT parse', status(out)); return None
    sh=[x for x in new if 'inRangeInt' in p.succ(x)[-len(term)-40:]]
    sh=[max(new)] if len(sh)!=1 else sh
    use=[x for x in new if x not in sh][0]
    p.hide('R', '.', g=sh[0]); s=[x for x in p.newgoals(O) if x!=use][0]
    p.r.raw('HIDE %d L .\n'%s); s=[x for x in p.newgoals(O) if x!=use][0]
    p.r.script('rule unhide_right;', s)
    return use, s
P.rangecut=rangecut
def inrange(p, g, term, tn, sreg, steps=3000):
    """cut inRangeInt(term); show: definition tn at subterm sreg, expand J-op + moduloInt, auto. returns use goal"""
    O={x for x,_ in p.goals()}-{g}
    out=p.r.script('cut "inRangeInt(%s)";'%term, g)
    new=p.newgoals(O)
    if 'ERR' in str(status(out)) or len(new)!=2: raise SystemExit('INRANGE parse %s'%status(out))
    sh=[x for x in new if re.search(r'(^|, )inRangeInt\(', p.succ(x))]
    if len(sh)!=1: raise SystemExit('INRANGE show? %s'%sh)
    use=[x for x in new if x not in sh][0]; s=sh[0]
    O2=O|{use}
    p.r.raw('HIDE %d R ^(?!inRangeInt\\(|\\w+ = null$)\n'%s); s=p.newgoals(O2)[0]
    p.appat(tn,'R','^inRangeInt',sreg,g=s); s=p.newgoals(O2)[0]
    for t in ['expand_addJint','expand_subJint','expand_mulJint']:
        if p.appat(t,'R','^inRangeInt',r'(add|sub|mul)Jint.*',g=s,fail=False): s=p.newgoals(O2)[0]; break
    p.appat('expand_moduloInteger','R','^inRangeInt',r'moduloInt.*',g=s); s=p.newgoals(O2)[0]
    p.r.raw('HIDE %d L .\n'%s); s=p.newgoals(O2)[0]
    if not p.tryauto(s, steps): raise SystemExit('INRANGE show open')
    return use
P.inrange=inrange
def fixq(p, g, term, tn, sreg, steps=5000):
    """inrange cut for query term, then moduloIntFixpoint on moduloInt(term) in antecedent, tryauto"""
    use=p.inrange(g, term, tn, sreg)
    O={x for x,_ in p.goals()}-{use}
    n=0
    while p.appat('moduloIntFixpoint','L','.',r'moduloInt\(%s\)'%sreg, g=use, fail=False):
        use=p.newgoals(O)[0]; n+=1
        if n>5: break
    return use, p.tryauto(use, steps)
P.fixq=fixq
def fixq2(p, g, term, sreg, steps=5000, pre=150):
    """after an inrange cut: short auto, re-cut inRangeInt(term) (auto show), apply moduloIntFixpoint at moduloInt(sreg) in antecedent, auto"""
    O={x for x,_ in p.goals()}-{g}
    p.r.raw('STEPS %d %d\n'%(g,pre)); nw=p.newgoals(O)
    if not nw: return None, True
    g=nw[0]
    p.st('cut "inRangeInt(%s)";'%term, g); new=p.newgoals(O)
    sh=[x for x in new if re.search(r'(^|, )inRangeInt\(', p.succ(x))][0]; use=[x for x in new if x!=sh][0]
    if not p.tryauto(sh, 1000): raise SystemExit('fixq2 show open')
    O2={x for x,_ in p.goals()}-{use}
    n=0
    while n<6 and p.appat('moduloIntFixpoint','L','.',r'moduloInt\(%s\)'%sreg, g=use, fail=False):
        use=p.newgoals(O2)[0]; n+=1
    print('fixpoints', n)
    return use, p.tryauto(use, steps)
P.fixq2=fixq2
QTERMS=[
 (r'bucket_pointers\.countElement\(values, begin, end, overflow, (\w+)\) @(heapAfter_\w+)', 'bucket_pointers.countElement(values, begin, end, overflow, {0})@{1}', 'de.wiesler.BucketPointers::countElement({1}, bucket_pointers, values, begin, end, overflow, {0})', 'Definition_axiom_for_countElement_in_de_wiesler_BucketPointers'),
 (r'de\.wiesler\.Permute\.countBucketElementsEverywhere\(values, begin, end, (\w+), bucket_pointers, classifier\) @(heapAfter_\w+)', None, 'de.wiesler.Permute::countBucketElementsEverywhere({1}, values, begin, end, {0}, bucket_pointers, classifier)', 'Definition_axiom_for_countBucketElementsEverywhere_in_de_wiesler_Permute'),
]
def solve_leaf(p, g, steps=5000, depth=0):
    """generic: tryauto; forall -> install; query in-range fix"""
    if p.tryauto(g, steps): return []
    sc=p.succ(g)
    tail=sc.split(', values = null, ')[-1] if ', values = null, ' in sc else sc
    if tail.startswith('\\forall') and depth<2:
        L=p.install(g, steps)
        out=[]
        for x in L: out+=p.solve_leaf(x, steps, depth+1)
        return out
    for rx,_,fterm,tn in QTERMS:
        m=re.search(rx, tail)
        if m:
            term=fterm.format(*m.groups())
            sreg=re.escape(m.group(0))
            try:
                use=p.inrange(g, term, tn, rx.replace(r'(\w+)', r'\w+').replace(r'(heapAfter_\w+)', m.group(2)))
                u,ok=p.fixq2(use, term, sreg, steps)
                if ok: return []
                return [u]
            except SystemExit as e:
                print('solve_leaf fail', e); return [g]
    return [g]
P.solve_leaf=solve_leaf
def split_solve(p, g, steps=5000, simp=True):
    O={x for x,_ in p.goals()}-{g}
    if simp: p.st('macro "simp-upd";', g, fail=False)
    for x in p.newgoals(O): p.andsplit(x)
    L=p.newgoals(O); out=[]
    for x in L: out+=p.solve_leaf(x, steps)
    return out
P.split_solve=split_solve
LEMCLS={'classifier':'Classifier','bucket_pointers':'BucketPointers','de.wiesler.Buffers':'Buffers','de.wiesler.Functions':'Functions','de.wiesler.Permute':'Permute'}
def lemma_leaf(p, g, steps=5000):
    """succ tail 'recv.m(args)@h = TRUE': apply Contract_axiom_for_m_in_Cls, then auto"""
    sc=p.succ(g); tail=sc.split(', values = null, ')[-1]
    m=re.match(r'^([\w.]+?)\.(\w+)\(', tail)
    if not m or m.group(1) not in LEMCLS: return False
    tn='Contract_axiom_for_%s_in_de_wiesler_%s'%(m.group(2),LEMCLS[m.group(1)])
    O={x for x,_ in p.goals()}-{g}
    if not p.appat(tn,'R',r'^'+re.escape(tail[:40]),re.escape(m.group(1))+r'\.'+m.group(2)+r'\(.*',g=g,fail=False): return False
    x=p.newgoals(O)[0]
    if p.tryauto(x, steps): return True
    x=p.saturate(x)
    if isinstance(x,list): p.r.raw('PRUNE %d\n'%g); return False
    if p.tryauto(x, steps): return True
    if p.foc(x, HEAVY, '.*', steps): return True
    p.r.raw('PRUNE %d\n'%g); return False
P.lemma_leaf=lemma_leaf
def andleft_all(p, g, freg, maxn=40):
    O={x for x,_ in p.goals()}-{g}
    n=0
    while n<maxn and p.appat('andLeft','L',freg,r'.*',g=g,fail=False):
        g=p.newgoals(O)[0]; n+=1
    return g
P.andleft_all=andleft_all
def foc(p, g, hideL, keepR, steps=3000, prune=True):
    O={x for x,_ in p.goals()}-{g}
    p.r.raw('HIDE %d L %s\n'%(g,hideL)); g1=p.newgoals(O)[0]
    p.r.raw('HIDE %d R ^(?!%s)\n'%(g1,keepR)); g1=p.newgoals(O)[0]
    p.r.raw('STEPS %d %d\n'%(g1,steps))
    left=p.newgoals(O)
    if left and prune: p.r.raw('PRUNE %d\n'%g); return False
    return not left
P.foc=foc
def appall(p, g, tn, sreg, maxn=50):
    O={x for x,_ in p.goals()}-{g}
    out=p.r.raw('APPALL %d %s ||| %s ||| %d\n'%(g,tn,sreg,maxn))
    st=[l for l in out if l.startswith('APPALL')]
    nw=p.newgoals(O)
    print(tn[:60], st)
    return nw[0] if len(nw)==1 else (g if not nw else nw)
P.appall=appall
BASEF=[('Contract_axiom_for_lastReadOf_in_de_wiesler_BucketPointers', r'bucket_pointers\.lastReadOf\(.*'),
       ('Contract_axiom_for_nextWriteOf_in_de_wiesler_BucketPointers', r'bucket_pointers\.nextWriteOf\(.*'),
       ('Definition_axiom_for_toReadCountOfBucket_in_de_wiesler_BucketPointers', r'bucket_pointers\.toReadCountOfBucket\(.*')]
def saturate(p, g, items=BASEF):
    for tn,sr in items:
        g=p.appall(g, tn, sr)
    return g
P.saturate=saturate
HEAVY=r'\\forall|isClassOf|countElement|\$inv|elementsToRead|written|Classified|countClass|swap_[12]\.|overflow\.'
def brief(p, g, maxlen=220, pat=None, fn=None):
    s=p.show(g)
    if fn: open(fn,'w').write(s)
    a,b=s.split('==>')
    A=[f for f in _split_formulas(a) if len(f)<=maxlen and (pat is None or re.search(pat,f))]
    B=[f for f in _split_formulas(b) if not re.match(r'^[\w.]+ = (null|[\w.]+)$', f)]
    return 'A: '+' ;; '.join(A)+'\n==> '+' ;; '.join(x[:400] for x in B)
P.brief=brief
def depat(p, g, sreg, side='R', freg='.', steps=6000, nth=0):
    """DEP at subterm sreg, impLeft on the new implication, auto on show branch. returns use goal or None"""
    O={x for x,_ in p.goals()}-{g}
    out=p.r.raw('DEP %d %s %s ||| %s ||| %d\n'%(g,side,freg,sreg,nth))
    st=[l for l in out if l.startswith(('DEP step','APPLIED','NOT'))]
    print('DEP', st[:2])
    if not any(l=='APPLIED' for l in st): return None
    g1=p.newgoals(O)[0]
    a=_split_formulas(p.show(g1).split('==>')[0])
    imp=[f for f in a if ' -> ' in f and re.search(sreg.replace('\\(','(').split('(')[0].split('.')[-1], f) and 'wellFormed' in f]
    O1=O
    out=p.r.raw('INST %d impLeft L %s\n'%(g1, r'wellFormed\(heap.*->'))
    new=p.newgoals(O1)
    if len(new)!=2: print('DEP impLeft?', new); return g1
    sh=[x for x in new if 'wellFormed' in p.succ(x)[-3000:] ]
    use=[x for x in new if x not in sh]
    if len(sh)!=1 or len(use)!=1: print('DEP split?', sh, use); return None
    ok=p.tryauto(sh[0], steps)
    print('DEP show', ok)
    if not ok: return None
    return use[0]
P.depat=depat
def prepinv(p, g):
    O={x for x,_ in p.goals()}-{g}
    if p.appat('Class_invariant_axiom_for_de_wiesler_BucketPointers','L',r'^bucket_pointers\.\$inv$',r'.*',g=g,fail=False):
        g=p.newgoals(O)[0]
    return g
P.prepinv=prepinv
QRX=r'((?:bucket_pointers|classifier)\.\w+\((?:[^()]|\([^()]*\))*\)) @heapAfter_copy_nonoverlapping|((?:bucket_pointers|classifier)\.\$inv)@heapAfter_copy_nonoverlapping'
def leafsolve(p, g, steps=4000):
    if p.tryauto(g, steps): return True
    O0={x for x,_ in p.goals()}-{g}
    x=g
    try:
        y=p.appall(x, 'intSelectInInt', r'.*\[\d+\].*', 6)
        if isinstance(y,int): x=y
        if p.tryauto(x, steps): return True
        for k in range(3):
            sc=p.succ(x); tail=sc.split(', values = null, ')[-1]
            m=re.search(QRX, tail)
            if not m: break
            t=m.group(0)
            u=p.depat(x, re.escape(t).replace(r'\ ',' '))
            if u is None: break
            x=u
            if p.tryauto(x, steps): return True
        y=p.saturate(x)
        if isinstance(y,int): x=y
        if p.tryauto(x, steps): return True
        if p.lemma_leaf(x, steps): return True
    except BaseException as e: print('leafsolve err', e)
    p.r.raw('PRUNE %d\n'%g); return False
P.leafsolve=leafsolve
