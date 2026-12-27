def lab(g): return p.r.raw('PATH %d'%g)[0]
rem=[]
for g,_ in sorted(p.goals()):
    L=lab(g)
    if L.endswith('Invariant Initially Valid'):
        print('INIT', p.tryauto(g, 30000))
    elif L.endswith('Pre (swap_block)'):
        O={x for x,_ in p.goals()}-{g}
        p.st('cut "first_is_current_swap_0 = TRUE";', g)
        for x in p.newgoals(O): rem+=p.split_solve(x)
    else:
        rem+=p.split_solve(g)
print('REM', rem)
for x in rem: print(x, p.succ(x)[-400:])
