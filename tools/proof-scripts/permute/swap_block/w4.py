import os
exec(open('/home/tmp/claude-5720/s/220923667373/scratchpad/wjS2-tmp/sol.py').read())
N1=int(os.environ.get('N1','20000')); N2=int(os.environ.get('N2','8000'))
p.strat('CLASS_AXIOM_OPTIONS_KEY','CLASS_AXIOM_DELAYED')
for g in mine:
    try:
        k=key(p,g)
        if k in SOL:
            p.strat('CLASS_AXIOM_OPTIONS_KEY','CLASS_AXIOM_OFF')
            r=SOL[k](p,g); print('R', g, 'SOL', r, flush=True)
            p.strat('CLASS_AXIOM_OPTIONS_KEY','CLASS_AXIOM_DELAYED')
            continue
        if p.tryauto(g, N1): print('R', g, 'AUTO', flush=True); continue
        L=p.leaves(g)
        bad=[x for x in L if not p.tryauto(x,N2)]
        print('R', g, 'LEAVES', len(L), 'BAD', bad, flush=True)
    except BaseException as e: print('ERR', g, e, flush=True)
