import sys
exec(open('/home/tmp/claude-5720/s/220923667373/scratchpad/wjS2-tmp/sol.py').read())
GO=globals().get('GO')
for g in GO:
    p.r.raw("PRUNE %d\n"%g)
    k=key(p,g); fn=SOL.get(k)
    if fn is None: print('NOSOL', g, k); continue
    print('RUN', g, k[-60:], '->', fn(p,g))
