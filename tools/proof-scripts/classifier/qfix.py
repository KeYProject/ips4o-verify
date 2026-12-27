import re
def qfix(r, sc, ids, g, depth=0):
    """case-split on wrap quotients l_N appearing as l_N * 2147483648 / 4294967296"""
    txt='\n'.join(r.raw(f'SHOW {g}\n'))
    vs=sorted(set(re.findall(r'\b(l_\d+|quotient_\d+) \* -?(?:2147483648|4294967296)\b', txt)))
    pending=[g]
    for v in vs:
        nxt=[]
        for x in pending:
            if x not in ids(): continue
            b=ids(); sc(f'cut "{v} >= 1";',x)
            for y in sorted(ids()-b): sc('auto steps=4000;',y)
            for y in sorted(ids()-b):
                b2=ids(); sc(f'cut "{v} <= -1";',y)
                for z in sorted(ids()-b2): sc('auto steps=4000;',z)
                nxt += sorted(ids()-b2)
        pending=[p for p in nxt if p in ids()]
        if not pending: break
    return pending
