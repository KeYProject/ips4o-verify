from lib import *
from lib import _split_formulas, _norm
CLS={'classifier':'Classifier','bucket_pointers':'BucketPointers','de.wiesler.Buffers':'Buffers','de.wiesler.Functions':'Functions','de.wiesler.Permute':'Permute'}
QRX2=r'((?:bucket_pointers|classifier)\.\w+\((?:[^()]|\([^()]*\))*\)) ?@(heapAfter_\w+|heap\[anon\(\{\(bucket_pointers\.buffer, arr\(moduloInt\( 1 \+ moduloInt\( \w+ \* 2\)\)\)\)\}, anon_heap_LOOP_0<<anonHeapFunction>>\)\])|((?:bucket_pointers|classifier)\.\$inv)@(heapAfter_\w+)'
def forms(p,x,side='R'):
    return [l[2:] for l in p.r.raw('FORMS %d %s\n'%(x,side)) if l.startswith('F ')]
P.forms=forms
TRIV=re.compile(r'^[\w.\[\]]+ = [\w.\[\]]+$')
def _target(p,x):
    return [f for f in forms(p,x) if not TRIV.match(f)]
def tail(p,x):
    T=_target(p,x)
    return ' ;; '.join(T)
def cands(p,x):
    t=tail(p,x)
    return [m.group(0) for m in re.finditer(QRX2, t)]
def norm(p, g, n=400):
    O={x for x,_ in p.goals()}-{g}
    p.r.raw('STEPS %d %d\n'%(g,n))
    nw=p.newgoals(O)
    if not nw: return True
    if len(nw)==1: return nw[0]
    p.r.raw('PRUNE %d\n'%g); return g
P.norm=norm
def gsolve(p, g, steps=4000, depth=3):
    if p.tryauto(g, steps): return True
    x=g
    y=p.appall(x, 'intSelectInInt', r'.*\[.*\].*', 6)
    if isinstance(y,int) and y!=x:
        x=y
        if p.tryauto(x, steps): return True
    for k in range(depth):
        cs=cands(p,x)
        progressed=False
        for t in cs:
            u=p.depat(x, re.escape(t).replace(r'\ ',' '))
            if u is None: continue
            x=u; progressed=True
            if p.tryauto(x, steps): return True
            break
        if not progressed: break
    t=tail(p,x)
    if t.startswith('\\forall') and depth>0:
        try:
            L=p.install(x, steps)
            bad=[l for l in L if gsolve(p,l,steps,depth-1) is not True]
            if not bad: return True
            return bad[0]
        except BaseException as e: print('install err', e); return x
    m=re.match(r'^([\w.]+?)\.(\w+)\(', t)
    if m and m.group(1) in CLS and depth>0:
        u=chain(p, x, re.escape(t.split(' = TRUE')[0].split(' @')[0])+'.*', steps=steps, sub=lambda p,l,s: gsolve(p,l,s,depth-1))
        if u is not None and p.tryauto(u, steps): return True
    return x
P.gsolve=gsolve
def leaves(p, g):
    O={x for x,_ in p.goals()}-{g}
    p.st('macro "simp-upd";', g, fail=False)
    for x in p.newgoals(O): p.andsplit(x)
    return p.newgoals(O)
P.leaves=leaves
def chain(p, x, sreg, tn=None, side='R', freg='.', steps=4000, sub=None):
    """apply Contract_axiom at subterm sreg; impLeft; premise leaves solved by sub (default gsolve). returns use goal or None"""
    O={y for y,_ in p.goals()}-{x}
    if tn is None:
        m=re.match(r'^\^?\\?\(?([\w.\\]+?)\\\.(\w+)', sreg) or re.match(r'^([\w.]+?)\.(\w+)', sreg)
        recv=m.group(1).replace('\\',''); tn='Contract_axiom_for_%s_in_de_wiesler_%s'%(m.group(2),CLS[recv])
    T0=_target(p,x)
    if not p.appat(tn, side, freg, sreg, g=x, fail=False): print('CHAIN no app', tn); return None
    x1=p.newgoals(O)[0]
    name=tn.split('_for_')[1].split('_in_')[0]
    c1=p.succ(x1).count(',')
    out=p.r.raw('INST %d impLeft L %s\n'%(x1, r'^\(?.*->.*\b%s\('%name))
    new=p.newgoals(O)
    if len(new)!=2: print('CHAIN impLeft?', new); return x1
    # premise branch: the one whose succedent got a new formula with ' & ' or wellFormed
    sh=max(new, key=lambda y: len(p.succ(y)))
    use=[y for y in new if y!=sh][0]
    O2=O|{use}
    for f in T0:
        p.r.raw('HIDE %d R %s\n'%(sh, '^'+re.escape(f)+'$'))
        sh=[y for y in p.newgoals(O) if y!=use][0]
    if not p.tryauto(sh, steps):
        L=p.andsplit(sh)
        bad=[]
        for l in L:
            r=(sub or gsolve)(p, l, steps)
            if r is not True: bad.append(r)
        if bad: print('CHAIN premise open', bad); return None
    return use
P.chain=chain
def depat2(p, g, sreg, side='R', freg='.', steps=6000, nth=0):
    O={x for x,_ in p.goals()}-{g}
    out=p.r.raw('DEP %d %s %s ||| %s ||| %d\n'%(g,side,freg,sreg,nth))
    st=[l for l in out if l.startswith(('DEP step','APPLIED','NOT'))]
    print('DEP', st[:2])
    if not any(l=='APPLIED' for l in st): return None
    g1=p.newgoals(O)[0]
    c1=len(p.succ(g1))
    out=p.r.raw('INST %d impLeft L %s\n'%(g1, r'wellFormed\(heap.*->'))
    new=p.newgoals(O)
    if len(new)!=2: print('DEP impLeft?', new); return g1
    sh=max(new, key=lambda y: len(p.succ(y)))
    use=[x for x in new if x!=sh][0]
    ok=p.tryauto(sh, steps)
    print('DEP show', ok)
    if not ok:
        p.r.raw('PRUNE %d\n'%g1); p.r.raw('PRUNE %d\n'%g)
        return None
    return use
P.depat=depat2
def cut2(p, g, f):
    """cut f; returns (show, use)"""
    O={x for x,_ in p.goals()}-{g}
    out=p.r.script('cut "%s";'%f, g)
    if 'ERR' in str(status(out)): raise SystemExit('cut parse '+str(status(out)))
    new=p.newgoals(O)
    fn=''.join(f.split())
    # show branch: new formula in succedent (first), use: in antecedent
    sh=[x for x in new if any(''.join(z.split())==fn or fn in ''.join(z.split()) for z in forms(p,x,'R')[:1])]
    if len(sh)!=1: sh=[max(new, key=lambda y: len(p.succ(y)))]
    use=[x for x in new if x!=sh[0]][0]
    return sh[0], use
P.cut2=cut2
def cutdep(p, g, f, sreg, steps=4000, pre=None):
    """cut f; show: [pre(p,s)] then DEP at sreg in succ (repeat up to 2), tryauto. returns use goal"""
    sh,use=cut2(p,g,f)
    O={x for x,_ in p.goals()}-{use}
    s=sh
    if pre: s=pre(p,s)
    for k in range(3):
        if p.tryauto(s, steps): return use
        u=depat2(p, s, sreg)
        if u is None: break
        s=u
    raise SystemExit('cutdep show open %s : %s'%(s, f[:100]))
P.cutdep=cutdep
def contract(p, g, tn, sreg, side=None, freg='.', steps=6000, prem=None):
    """apply taclet tn at subterm sreg (side R then L); impLeft on resulting implication; premise: prem(p,x) or tryauto. returns use goal"""
    O={x for x,_ in p.goals()}-{g}
    ok=False
    for sd in ([side] if side else ['R','L']):
        if p.appat(tn, sd, freg, sreg, g=g, fail=False): ok=True; break
    if not ok: raise SystemExit('contract: not applicable '+tn)
    x1=p.newgoals(O)[0]
    name=tn.split('_for_')[1].split('_in_')[0]
    imps=[f for f in forms(p,x1,'L') if ' -> ' in f and name in f]
    out=p.r.raw('INST %d impLeft L %s\n'%(x1, r'->.*\b%s\('%name))
    new=p.newgoals(O)
    if len(new)!=2: raise SystemExit('contract impLeft? %s'%new)
    sh=max(new, key=lambda y: len(p.succ(y)))
    use=[y for y in new if y!=sh][0]
    if prem: r=prem(p, sh)
    else: r=p.tryauto(sh, steps)
    if r is not True: raise SystemExit('contract premise open %s'%sh)
    return use
P.contract=contract
def key(p, g):
    s=p.r.raw('PATH %d\n'%g)[0]
    return re.sub(r'\[\d+\] ', '', s).replace('PATH / ','')
P.key=key
def att(p, x, tn, sreg, side='R', freg='.', steps=5000):
    """apply tn at sreg; tryauto; on failure prune back. returns True/False"""
    O={y for y,_ in p.goals()}-{x}
    if not p.appat(tn, side, freg, sreg, g=x, fail=False): return False
    y=p.newgoals(O)
    if len(y)==1 and p.tryauto(y[0], steps): return True
    p.r.raw('PRUNE %d\n'%x); return False
P.att=att
def solve_leaves(p, g, fn, steps=4000):
    """leaves of g; each leaf: tryauto, else fn(p, leaf) -> True/False. returns list of open leaves"""
    L=p.leaves(g); bad=[]
    for l in L:
        if p.tryauto(l, steps): continue
        try:
            r=fn(p, l)
        except SystemExit as e: print('LEAF ERR', e); r=False
        if r is not True: bad.append(l)
    return bad
P.solve_leaves=solve_leaves
def lemma(p, x, term, cls, steps=6000, defn=True, showfn=None):
    """cut term = TRUE (a lemma model method call); show: Contract_axiom + auto; use: Definition_axiom (if defn). returns use goal"""
    name=re.match(r"^(?:[\w.]+?)(?:\.|::)(\w+)\(", term).group(1)
    sh,use=cut2(p,x,term+' = TRUE')
    O={y for y,_ in p.goals()}-{sh}
    tn='Contract_axiom_for_%s_in_de_wiesler_%s'%(name,cls)
    if showfn: ok=showfn(p,sh)
    else:
        if not p.appat(tn,'R','.',r'.*\b%s\(.*'%name,g=sh,fail=False): raise SystemExit('lemma: contract n/a '+name)
        s2=p.newgoals(O)[0]
        ok=p.tryauto(s2, steps)
    if ok is not True: raise SystemExit('lemma show open %s'%name)
    if defn:
        O={y for y,_ in p.goals()}-{use}
        if p.appat('Definition_axiom_for_%s_in_de_wiesler_%s'%(name,cls),'L','.',r'.*\b%s\(.*'%name,g=use,fail=False):
            use=p.newgoals(O)[0]
    return use
P.lemma=lemma
def allinst(p, x, regex, t, hide=False):
    O={y for y,_ in p.goals()}-{x}
    tn='allLeftHide' if hide else 'allLeft'
    out=p.r.raw('INST %d %s L %s ||| t=%s\n'%(x,tn,regex,t))
    ok=any('APPLIED'==l.strip() for l in out)
    if not ok: raise SystemExit('allinst failed %s'%regex[:60])
    return p.newgoals(O)[0]
P.allinst=allinst
def app(p, x, tn, sreg, side='R', freg='.', fail=True):
    O={y for y,_ in p.goals()}-{x}
    ok=p.appat(tn, side, freg, sreg, g=x, fail=False)
    if not ok:
        if fail: raise SystemExit('app n/a %s'%tn)
        return x
    return p.newgoals(O)[0]
P.app=app
def mfix(p, x, sreg, side='R', freg='.'):
    """moduloIntFixpointInline at a moduloInt subterm matching sreg"""
    return p.app(x, 'moduloIntFixpointInline', sreg, side=side, freg=freg)
P.mfix=mfix
def pull(p, x, sreg, side=None):
    """pullOut the first subterm matching sreg; returns (goal, skolem name)"""
    before=set(forms(p,x,'L'))
    O={y for y,_ in p.goals()}-{x}
    ok=False
    for sd in ([side] if side else ['R','L']):
        if p.appat('pullOut', sd, '.', sreg, g=x, fail=False): ok=True; break
    if not ok: raise SystemExit('pull n/a '+sreg[:80])
    y=p.newgoals(O)[0]
    new=[f for f in forms(p,y,'L') if f not in before]
    nm=None
    for f in new:
        m=re.match(r'^(.*) = (\w+)$', f)
        if m and re.fullmatch(sreg, m.group(1).strip()): nm=m.group(2)
    print('PULL', nm)
    return y, nm
P.pull=pull
def modelim(p, x, steps=8000, extra=()):
    """expand subJint/addJint, inline every moduloInt (fixpointInline), expand inRangeInt, auto"""
    for tn,rg in [('expand_subJint',r'subJint\(.*'),('expand_addJint',r'addJint\(.*')]+list(extra):
        x=p.appall(x, tn, rg, 40)
        if not isinstance(x,int): return x
    for k in range(3):
        y=p.appall(x, 'moduloIntFixpointInline', r'moduloInt\((?!.*anon).*', 40)
        if not isinstance(y,int) or y==x: break
        x=y
    x=p.appall(x, 'expandInRangeInt', r'inRangeInt\(.*', 60)
    if not isinstance(x,int): return x
    return p.tryauto(x, steps) or x
P.modelim=modelim
def arith(p, x, keepL, keepR=None, steps=3000, prune=True, expand=True):
    """hide succ except first target (or keepR), hide antecedent not matching keepL; expandInRangeInt; STEPS. prune on failure"""
    O={y for y,_ in p.goals()}-{x}
    t0=_target(p,x)[0]
    y=x
    if keepR is None:
        for f in forms(p,y,'R'):
            if f!=t0:
                p.r.raw('HIDE %d R ^%s$\n'%(y, re.escape(f))); y=p.newgoals(O)[0]
    else:
        p.r.raw('HIDE %d R ^(?!.*(%s)).*\n'%(y,keepR)); y=p.newgoals(O)[0]
    p.r.raw('HIDE %d L ^(?!.*(%s)).*\n'%(y,keepL)); y=p.newgoals(O)[0]
    if expand:
        z=p.appall(y, 'expandInRangeInt', r'inRangeInt\(.*', 60)
        if isinstance(z,int): y=z
    p.r.raw('STEPS %d %d\n'%(y,steps))
    left=p.newgoals(O)
    if left and prune: p.r.raw('PRUNE %d\n'%x); return False
    return True if not left else left
P.arith=arith
def mfix2(p, x, sreg, side=None, keepL=r'.', steps=3000, freg='.'):
    """moduloInt(T) at sreg: fixpointInline; split \\if; branch !inRangeInt(T): prove inRangeInt(T) by arith(keepL). returns continuing goal (with inRangeInt(T), T = m)"""
    O={y for y,_ in p.goals()}-{x}
    ok=False
    for sd in ([side] if side else ['R','L']):
        if p.appat('moduloIntFixpointInline', sd, freg, sreg, g=x, fail=False): ok=True; break
    if not ok: raise SystemExit('mfix2 n/a '+sreg[:80])
    y=p.newgoals(O)[0]
    ifs=[f for f in forms(p,y,'L') if f.startswith('\\if (inRangeInt(')]
    out=p.r.raw('APPAT %d ifthenelse_split L ^%s$ ||| .*\n'%(y, re.escape(ifs[-1])))
    new=p.newgoals(O)
    if len(new)!=2: raise SystemExit('mfix2 split? %s'%new)
    bad=[z for z in new if any(f.startswith('!inRangeInt(') or f.startswith('!(inRangeInt(') for f in forms(p,z,'L'))]
    if len(bad)!=1:
        # try: the bad branch has inRangeInt in succedent after simplification
        bad=[z for z in new if any(f.startswith('inRangeInt(') for f in forms(p,z,'R'))]
    if len(bad)!=1: raise SystemExit('mfix2 which? %s'%new)
    b=bad[0]; good=[z for z in new if z!=b][0]
    O2={y for y,_ in p.goals()}-{b}
    nl=p.app(b,'notLeft', r'.*', side='L', freg=r'^!\(?inRangeInt\(', fail=False)
    if nl!=b: b=nl
    r=p.arith(b, keepL, keepR=r'^inRangeInt\(', steps=steps)
    if r is not True: raise SystemExit('mfix2 range open')
    return good
P.mfix2=mfix2
def rangeof(p, x, term, tn, sreg):
    """cut inRangeInt(term); show: definition tn at sreg, expand J-op, moduloIntIsInRangeInt; returns use goal"""
    sh,use=cut2(p,x,'inRangeInt(%s)'%term)
    O={y for y,_ in p.goals()}-{sh}
    p.r.raw('HIDE %d R ^(?!inRangeInt\\(|[\\w.]+ = null$).*\n'%sh); s=p.newgoals(O)[0]
    s=p.app(s, tn, sreg, side='R')
    for t in ['expand_subJint','expand_addJint','expand_mulJint']:
        s2=p.app(s, t, r'(sub|add|mul)Jint.*', side='R', fail=False)
        if s2!=s: s=s2; break
    if not p.tryauto(s, 300): raise SystemExit('rangeof show open '+term)
    return use
P.rangeof=rangeof
