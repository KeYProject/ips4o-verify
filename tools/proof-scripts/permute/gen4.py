for g in mine:
    try:
        rem=p.split_solve(g, 2500)
        bad=[x for x in rem if not p.leafsolve(x, 4000)]
        print('R', g, 'BAD', bad, flush=True)
        for x in bad: print('  ', x, p.succ(x)[-200:], flush=True)
    except BaseException as e: print('ERR', g, e, flush=True)
