DEBUG=False
KL=r'classify\(values|classify\(buffer|values\[|buffer\['
KR=r'classify'
PROT=r'classify\(values|classify\(buffer|values\[.*= buffer|buffer\[.*= values'
AR=r'\b(start|head_stop|tail_start|offset|len|i_0|stop)\b'
def attempt(p, g, steps=4000):
    O={x for x,_ in p.goals()}-{g}
    def nx(): return [x for x,_ in p.goals() if x not in O][0]
    try:
        p.inst('allLeft','L',r'i >= head_stop \+ start \* -1 \|',{'t':'i_0 - start'},g=g)
        p.inst('allLeft','L',r'i >= head_stop \* -1 \+ len \+ start \|',{'t':'i_0 - tail_start'},g=nx())
        p.inst('allLeft','L',r'i >= len \+ offset \|',{'t':'offset + (i_0 - start)'},g=nx())
        p.inst('allLeft','L',r'i >= len \+ offset \|',{'t':'offset + (head_stop - start) + (i_0 - tail_start)'},g=nx())
        p.inst('allLeft','L',r'i <= -1 \+ head_stop \|',{'t':'i_0'},g=nx())
    except SystemExit:
        p.r.raw('PRUNE %d\n'%g); return False
    g1=nx()
    p.hide('L', r'^\\forall', g=g1); g1=nx()
    r=p.focus2(g1, KL, KR, steps, prune=not DEBUG, protect=PROT, arith=AR)
    if r is not True and DEBUG: return r
    if r is not True: p.r.raw('PRUNE %d\n'%g); return False
    return True
