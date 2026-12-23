import sys,re; sys.path.insert(0,'/home/tmp/claude-5720/s/220923667373/scratchpad/bp2')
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
def apply_where(p, rule_on, marker, maxocc=40):
    """apply rule with occ loop until normalized sequent contains marker (new)."""
    g0=p.g(); before=_norm(p.show(g0)).count(marker)
    for k in range(maxocc):
        out=p.r.script(rule_on+' occ=%d;'%k, g0)
        from drv import status
        if 'ERR' in str(status(out)): raise SystemExit('apply_where: no match for '+marker+' '+str(status(out)))
        g=p.g()
        if _norm(p.show(g)).count(marker)>before and g==g0 or _norm(p.show(g)).count(marker)>before: print('  applied occ',k); return
        p.r.raw('PRUNE %d\n'%g0)
P.apply_where=apply_where
