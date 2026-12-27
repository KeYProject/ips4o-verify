import os
N1=int(os.environ.get('N1','3000')); N2=int(os.environ.get('N2','4000'))
for g in mine:
    try:
        if p.tryauto(g, N1): print('R', g, 'AUTO', flush=True); continue
        O={x for x,_ in p.goals()}-{g}
        p.st('macro "simp-upd";', g, fail=False)
        for x in p.newgoals(O): p.andsplit(x)
        L=p.newgoals(O)
        bad=[x for x in L if not p.tryauto(x,N2)]
        print('R', g, 'LEAVES', len(L), 'BAD', bad, flush=True)
        for x in bad: print('  ', x, p.succ(x)[-300:], flush=True)
    except BaseException as e: print('ERR', g, e, flush=True)
