import re
from h import *
from fsplit import *
KDEBUG=False
def keepauto(p, g, keepL=SIMPLE, steps=4000, hideR=None, nomod=False, inline=False):
    """hide antecedent formulas not matching keepL (and optionally succedent matching hideR), auto; prune on failure"""
    O={x for x,_ in p.goals()}-{g}
    p.r.raw('HIDE %s L ^(?!.*(%s)).*\n'%(g, keepL)); s=nx(p,O)[0]
    if hideR: p.r.raw('HIDE %s R %s\n'%(s, hideR)); s=nx(p,O)[0]
    if inline:
        left=demod(p,s,steps)
    else:
        if nomod: p.r.raw('NOTACLET expand_moduloInteger %d\n'%s)
        p.safeauto(s, steps); left=nx(p,O)
        if nomod and left:
            for x in left:
                y=litmod(p,x)
                if y is not None:
                    p.r.raw('NOTACLET expand_moduloInteger %d\n'%y); p.safeauto(y, 1000)
            left=nx(p,O)
    if left:
        print('KEEPAUTO fail', left[:3])
        import k as _k
        if _k.KDEBUG:
            for x in left[:2]:
                A,B=seq(p,x); print('KDBG L:\n'+'\n'.join(A)); print('KDBG R:', B)
        p.r.raw('PRUNE %d\n'%g); return False
    print('KEEPAUTO closed', g); return True
def prep(p, g, ops):
    """ops: list of ('def'|'con', name, cls, subregex) or ('inst', regex, term) or ('np',)"""
    O={x for x,_ in p.goals()}-{g}
    for op in ops:
        if op[0]=='def': g=appall(p,g,'Definition_axiom_for_%s_in_de_wiesler_%s'%(op[1],op[2]), op[3] if len(op)>3 else r'.*\b%s\(.*'%op[1], 10)
        elif op[0]=='con': g=appall(p,g,'Contract_axiom_for_%s_in_de_wiesler_%s'%(op[1],op[2]), op[3] if len(op)>3 else r'.*\b%s\(.*'%op[1], 10)
        elif op[0]=='inst':
            out=p.r.raw('INST %d allLeft L %s ||| t=%s\n'%(g,op[1],op[2]))
            ok=any('APPLIED'==l.strip() for l in out); print('INST',op[1][:30],op[2],ok)
            if ok: g=nx2(p,O)[0]
        elif op[0]=='np':
            p.st('macro "nosplit-prop";',g,fail=False); g=nx2(p,O)[0]
        elif op[0]=='oss':
            p.st('oss;',g,fail=False); g=nx2(p,O)[0]
    return g
def discharge(p, g, rx, keepL=SIMPLE, steps=3000, maxn=6, prx='.'):
    """for each antecedent implication whose text matches rx: impLeft, prove premise with keepL-focused auto"""
    for k in range(maxn):
        A,B=seq(p,g)
        cands=[f for f in A if ' -> ' in f and re.search(rx,f) and not f.startswith('\\forall') and re.search(prx, f.split(' -> ')[0])]
        if not cands: break
        f=cands[0]
        fr='^\\s*'+fre(f,80)
        u=implkeep(p,g,fr,keepL,steps)
        if u is None: print('DISCHARGE fail', f[:150]); return None
        g=u
    return g
def conuse(p, g, name, cls, sub, keepL=SIMPLE, steps=3000, maxn=6):
    O={x for x,_ in p.goals()}-{g}
    g=appall(p,g,'Contract_axiom_for_%s_in_de_wiesler_%s'%(name,cls), sub, maxn)
    return discharge(p,g,r'%s\('%name,keepL,steps,prx=r'\$inv|<<SC>>|MAX_LEN|\$created|wellFormed')
SIMPLE2=r'^(?!.*( & | \| | -> |\\forall|\\exists|<<SC>>|<<impl>>|\\if|@heap|quotient|4294967296|\$created)).*$'
def keepauto2(p, g, keepL=SIMPLE2, steps=3000, rounds=(), nomod=True):
    """hide L not matching keepL; auto; then for each round (list of prep ops), apply to leftovers and auto again. prune g on failure"""
    O={x for x,_ in p.goals()}-{g}
    p.r.raw('HIDE %s L ^(?!.*(%s)).*\n'%(g, keepL)); s=nx(p,O)[0]
    if nomod: p.r.raw('NOTACLET expand_moduloInteger %d\n'%s)
    p.safeauto(s, steps); left=nx(p,O)
    for ops in rounds:
        if not left: break
        for x in left:
            O2={y for y,_ in p.goals()}-{x}
            y=prep(p,x,ops)
            if y in [z for z,_ in p.goals()]:
                if nomod: p.r.raw('NOTACLET expand_moduloInteger %d\n'%y)
                p.safeauto(y, steps)
        left=nx(p,O)
    if left and nomod:
        for x in left:
            y=litmod(p,x)
            if y is not None:
                p.r.raw('NOTACLET expand_moduloInteger %d\n'%y); p.safeauto(y, 1000)
        left=nx(p,O)
    if left:
        print('KEEPAUTO2 fail', left[:3])
        if KDEBUG:
            for x in left[:2]:
                A,B=seq(p,x); print('KDBG L:\n'+'\n'.join(A)); print('KDBG R:', B)
        p.r.raw('PRUNE %d\n'%g); return False
    print('KEEPAUTO2 closed', g); return True

def litmod(p, g):
    """for each literal moduloInt(c): cut inRangeInt(c) (trivial), then moduloIntFixpoint on the literal terms. returns new goal or None"""
    from lem import cutshow
    lits=sorted(set(re.findall(r'moduloInt\(\s*(-?\d+)\s*\)', p.show(g))))
    if not lits: return None
    for c in lits:
        v=int(c)
        if not (-2**31 <= v < 2**31): continue
        sh,use=cutshow(p,g,'inRangeInt(%d)'%v)
        O={x for x,_ in p.goals()}-{sh}
        p.r.raw('HIDE %s L .*\n'%sh); s=nx(p,O)[0]
        p.r.raw('HIDE %s R ^(?!\\s*inRangeInt).*\n'%s); s=nx(p,O)[0]
        p.safeauto(s, 300)
        if nx(p,O): print('LITMOD fail', c); return None
        g=appall(p,use,'moduloIntFixpoint',r'^\s*moduloInt\(\s*%s\s*\)$'%re.escape(c),10)
    return g
def rangefix(p, g, X, keep, modrx=None, steps=3000, dropL=r' -> |\\forall|@|bsum'):
    """cut inRangeInt(X) proven from keep-facts; then moduloIntFixpoint at moduloInt(X) (or terms matching modrx)"""
    from lem import cutkeep, fre
    g=cutkeep(p,g,'inRangeInt(%s)'%X, keep, steps=steps, dropL=dropL, nomod=True)
    if g is None: return None
    rx=r'^\s*moduloInt\(\s*'+fre(X,1000)+r'\s*\)$'
    g=appallrep(p,g,'moduloIntFixpoint',rx)
    if modrx: g=appallrep(p,g,'moduloIntFixpoint',modrx)
    return g
def _jterms(text):
    """innermost addJint/subJint(a, b) occurrences: list of (op, a, b)"""
    out=[]
    for m in re.finditer(r'(addJint|subJint)\(', text):
        i=m.end(); d=1; j=i; comma=None
        while j < len(text) and d>0:
            c=text[j]
            if c in '([': d+=1
            elif c in ')]': d-=1
            elif c==',' and d==1 and comma is None: comma=j
            j+=1
        if comma is None: continue
        a=text[i:comma].strip(); b=text[comma+1:j-1].strip()
        if 'Jint(' in a or 'Jint(' in b or '@' in a or '@' in b or '\\' in a or '\\' in b: continue
        out.append((m.group(1),' '.join(a.split()),' '.join(b.split())))
    seen=[]; 
    for t in out:
        if t not in seen: seen.append(t)
    return seen
def _toplev(b):
    d=0
    for c in b:
        if c in '([': d+=1
        elif c in ')]': d-=1
        elif c==' ' and d==0: return True
    return False
def jfix(p, g, keep, rounds=6, side='R'):
    """repeatedly: expand innermost add/subJint in the succedent and prove its argument in range from keep facts"""
    from lem import fre
    for r in range(rounds):
        A,B=seq(p,g)
        txt=' ;; '.join(x for x in (B if side=='R' else A+B) if '\\forall' not in x and '\\exists' not in x)
        ts=_jterms(txt)
        if not ts: return g
        op,a,b=ts[0]
        tn='expand_addJint' if op=='addJint' else 'expand_subJint'
        g=appallrep(p,g,tn,r'^\s*'+op+r'\(\s*'+fre(a,1000)+r'\s*,\s*'+fre(b,1000)+r'\s*\)$')
        bb=b if not _toplev(b) else '(%s)'%b
        X='%s %s %s'%(a, '+' if op=='addJint' else '-', bb)
        g2=rangefix(p,g,X,keep)
        if g2 is None: print('JFIX fail', X); return None
        g=g2
    return g
def depimpl(p, g, side, freg, sreg, keepL, steps=4000, nomod=True, pre=None):
    """dependency contract at subterm; then prove the premise of the new implication with keepL facts"""
    from lem import implkeep
    O={x for x,_ in p.goals()}-{g}
    ok=p.dep(side, freg, sreg, g=g, fail=False)
    if not ok: return None
    g=nx(p,O)[0]
    A,_=seq(p,g)
    imp=[a for a in A if ' -> ' in a and 'wellFormed' in a and '\\forall' not in a[:20]]
    if not imp: print('DEPIMPL no impl'); return None
    from lem import fre
    return implkeep(p,g,'^\\s*'+fre(imp[-1],60)+'.*',keepL=keepL,steps=steps,nomod=nomod,pre=pre)
def _modterms(text):
    out=[]
    for m in re.finditer(r'moduloInt\(', text):
        i=m.end(); d=1; j=i
        while j < len(text) and d>0:
            c=text[j]
            if c in '([': d+=1
            elif c in ')]': d-=1
            j+=1
        a=' '.join(text[i:j-1].split())
        if 'moduloInt(' in a or '@' in a or '\\' in a or 'Jint(' in a: continue
        if re.match(r'^-?\d+$', a): continue
        if a not in out: out.append(a)
    return out
def modfix(p, g, keep, maxn=8):
    """for each innermost moduloInt(X) in the sequent, try to prove inRangeInt(X) from keep facts and apply the fixpoint"""
    A,B=seq(p,g)
    F=[x for x in A+B if '\\forall' not in x and '\\exists' not in x]
    for a in _modterms(' ;; '.join(F))[:maxn]:
        g2=rangefix(p,g,a,keep)
        if g2 is not None: g=g2
        else: print('MODFIX skip', a[:80])
    return g
