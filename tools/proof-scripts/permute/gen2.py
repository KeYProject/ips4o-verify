for g in mine:
    try:
        rem=p.split_solve(g, 3000)
        bad=[x for x in rem if not p.lemma_leaf(x, 5000)]
        print('R', g, 'BAD', bad, flush=True)
        for x in bad: print('  ', x, p.succ(x)[-300:], flush=True)
    except BaseException as e: print('ERR', g, e, flush=True)
