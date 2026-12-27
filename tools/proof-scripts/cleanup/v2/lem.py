import re
from lib import status
def nx(p,O): return [x for x,_ in p.goals() if x not in O]
def cutshow(p, g, f):
    """cut f at g; return (show, use)"""
    O={x for x,_ in p.goals()}-{g}
    p.st('cut "%s";'%f, g)
    new=nx(p,O)
    fn=''.join(f.split())
    sh=[x for x in new if fn in ''.join(p.show(x).split('==>')[1].split())]
    if len(sh)!=1: sh=[max(new)]
    use=[x for x in new if x not in sh][0]
    return sh[0], use
def copyfact(p, g, f, hypre, t, eqs, steps=3000):
    """f = \\forall int i; (A -> values[i] = X); prove from hyp matching hypre instantiated with t (in terms of i_0)"""
    sh,use=cutshow(p,g,f)
    O={x for x,_ in p.goals()}-{sh}
    p.st('rule allRight;', sh); s=nx(p,O)[0]
    p.st('rule impRight;', s); s=nx(p,O)[0]
    p.st('rule andLeft;', s); s=nx(p,O)[0]
    sk=re.search(r'\b(i_\d+)\b', p.show(s).split('==>')[1]).group(1)
    p.inst('allLeft','L',hypre,{'t':t.replace('I',sk)},g=s); s=nx(p,O)[0]
    for e in eqs:
        s,ok=trycut4(p, s, e.replace('I',sk))
    p.hide('L', r'^\\forall', g=s); s=nx(p,O)[0]
    p.hide('L', r'isClassOfSlice', g=s); s=nx(p,O)[0]
    p.safeauto(s, steps)
    left=nx(p,O)
    print('COPYFACT', 'closed' if not left else left)
    return use, left
JJ=r'addJint|subJint|mulJint|moduloInt|/ 4294967296'
def trycut4(p, g, f, steps=10000, junk=JJ):
    O={x for x,_ in p.goals()}-{g}
    out=p.r.script('cut "%s";'%f, g)
    new=nx(p,O)
    if 'ERR' in str(status(out)) or len(new)!=2:
        if new!=[g]: p.r.raw('PRUNE %d\n'%g)
        print('TRYCUT parse/err', f[:80], status(out)); return g, False
    fn=''.join(f.split())
    sh=[x for x in new if fn in ''.join(p.show(x).split('==>')[1].split())]
    if len(sh)!=1: sh=[max(new)]
    use=[x for x in new if x not in sh][0]
    ok=p.arithfocus(sh[0], steps, keepR=re.escape(f.split(' ')[0]), extraJunk=junk) or p.arithfocus(sh[0], steps, keepR=re.escape(f.split(' ')[0]))
    if not ok:
        p.r.raw('PRUNE %d\n'%g); print('TRYCUT fail', f[:100]); return g, False
    print('TRYCUT ok', f[:100])
    return use, True
def implprem(p, g, fregex, steps=6000):
    """impLeft at the antecedent implication matching fregex; prove the premise by arithfocus; return use goal or None"""
    O={x for x,_ in p.goals()}-{g}
    ok=p.appat('impLeft','L',fregex,'.*',g=g,fail=False)
    if not ok: return None
    new=nx(p,O)
    # show branch: the one with a new succedent formula; use: antecedent got conclusion
    a=[(x,p.show(x)) for x in new]
    # the premise goal's succedent is longer
    a.sort(key=lambda xs: len(xs[1].split('==>')[1]))
    use,sh=a[0][0],a[1][0]
    O2={x for x,_ in p.goals()}-{sh}
    if not p.arithfocus(sh, steps, keepR=r'.*', extraJunk=JJ):
        if not p.arithfocus(sh, steps, keepR=r'.*'):
            print('IMPLPREM premise open', fregex); return None
    return use
def closefocus(p, g, keepL, steps=2000):
    O={x for x,_ in p.goals()}-{g}
    p.r.raw('HIDE %s L ^(?!.*(%s)).*\n'%(g, keepL)); g=nx(p,O)[0]
    p.r.raw('HIDE %s R .*( = null).*\n'%g); g=nx(p,O)[0]
    p.safeauto(g, steps)
    left=nx(p,O)
    return left
def lemcut(p, g, term, cls, steps=3000):
    """cut term = TRUE (static lemma of class cls), prove via Contract_axiom + focused auto, then expand Definition on use branch. returns use goal"""
    name=term.split('(')[0].split('.')[-1]
    sh,use=cutshow(p,g,term+' = TRUE')
    O={x for x,_ in p.goals()}-{sh}
    p.appat('Contract_axiom_for_%s_in_de_wiesler_%s'%(name,cls),'R','.*%s.*'%name,'.*%s.*'%name,g=sh)
    s=[x for x in nx(p,O)][0]
    p.r.raw('HIDE %s L .*(\\\\forall|isClassOfSlice|countElement\\().*\n'%s); s=[x for x in nx(p,O)][0]
    p.safeauto(s, steps)
    left=nx(p,O)
    if left: print('LEMCUT show open', term, left); raise SystemExit
    O={x for x,_ in p.goals()}-{use}
    p.appat('Definition_axiom_for_%s_in_de_wiesler_%s'%(name,cls),'L','.*%s.*'%name,'.*%s.*'%name,g=use)
    u=nx(p,O)[0]
    p.st('oss;',u); u=nx(p,O)[0]
    return u
