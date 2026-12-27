import os
N1=int(os.environ.get('N1','8000'))
for g in mine:
    try:
        if p.tryauto(g, N1): print('R', g, 'AUTO', flush=True); continue
        rem=p.split_solve(g, 5000)
        print('R', g, 'BAD', rem, flush=True)
        for x in rem: print('  ', x, p.succ(x)[-300:], flush=True)
    except BaseException as e: print('ERR', g, e, flush=True)
