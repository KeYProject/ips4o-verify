import os
N2=int(os.environ.get('N2','8000'))
p.strat('CLASS_AXIOM_OPTIONS_KEY','CLASS_AXIOM_OFF')
for g in mine:
    try:
        k=key(p,g)
        L=p.leaves(g)
        bad=[x for x in L if not p.tryauto(x,N2)]
        bad2=[]
        for x in bad:
            p.strat('DEP_OPTIONS_KEY','DEP_ON')
            ok=p.tryauto(x,20000)
            p.strat('DEP_OPTIONS_KEY','DEP_OFF')
            if ok: print('  DEPON closed', x, flush=True); continue
            r=p.gsolve(x, 6000)
            if r is True: print('  GSOLVE closed', x, flush=True); continue
            bad2.append(r if isinstance(r,int) else x)
        print('R', g, 'LEAVES', len(L), 'BAD', bad2, '|', k[-90:], flush=True)
        for x in bad2: print('   T', x, tail(p,x)[:600], flush=True)
    except BaseException as e: print('ERR', g, e, flush=True)
