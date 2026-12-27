import re
from lib import _divterms, BAD, status
import lemA
def divfix(p, g, maxn=10):
    s=' '.join(p.show(g).split())
    c=[]
    for a in _divterms(s):
        a=a.strip()
        if any(b in a for b in BAD): continue
        c.append('(%s) / 4294967296 = 0'%a)
    for f in sorted(set(c), key=len)[:maxn]:
        g,ok=p.trycut3(g,f)
    return g
def case(p, g, kind, steps=4000):
    O={x for x,_ in p.goals()}-{g}
    def nx(): return [x for x,_ in p.goals() if x not in O][0]
    if kind=='head':
        p.inst('allLeft','L',r'i >= head_stop \+ start \* -1 \|',{'t':'i_0 - start'},g=g)
        p.inst('allLeft','L',r'i >= len \+ offset \|',{'t':'offset + (i_0 - start)'},g=nx())
    else:
        p.inst('allLeft','L',r'i >= head_stop \* -1 \+ len \+ start \|',{'t':'i_0 - tail_start'},g=nx() if False else g)
        p.inst('allLeft','L',r'i >= len \+ offset \|',{'t':'offset + (head_stop - start) + (i_0 - tail_start)'},g=nx())
        p.inst('allLeft','L',r'i <= -1 \+ head_stop \|',{'t':'i_0'},g=nx())
    g1=nx()
    p.hide('L', r'^\\forall', g=g1); g1=nx()
    g1=divfix(p, g1)
    return p.focus2(g1, lemA.KL, lemA.KR, steps, prune=False, protect=lemA.PROT, arith=lemA.AR)
def solve(p, g):
    O={x for x,_ in p.goals()}-{g}
    p.st('cut "i_0 < head_stop";', g)
    new=[x for x,_ in p.goals() if x not in O]
    res=[]
    for x in new:
        a=' '.join(p.show(x).split('==>')[0].split())
        kind='head' if a.startswith('i_0 < head_stop') or a.startswith('i_0 <= -1 + head_stop') else 'tail'
        res.append((x,kind,case(p,x,kind)))
    return res
