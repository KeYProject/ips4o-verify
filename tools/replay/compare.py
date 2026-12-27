#!/usr/bin/env python3
"""compare.py <old log> <new log>: proofs that stopped / started closing. Exit code 1 on regressions."""
import sys
def load(f):
    d = {}
    for l in open(f, errors='replace'):
        if ' | ' in l:
            r, p = l.rstrip('\n').split(' | ', 1)
            d[p.removeprefix('./')] = 'closed 0' in r
    return d
a, b = load(sys.argv[1]), load(sys.argv[2])
reg = [p for p in a if a[p] and not b.get(p)]
gain = [p for p in b if b[p] and not a.get(p)]
print(f'old {sum(a.values())}/{len(a)} closed, new {sum(b.values())}/{len(b)} closed')
for t, l in (('REGRESSION', reg), ('GAIN', gain)):
    for p in sorted(l): print(t, p, '(missing in new log)' if p not in b else '')
sys.exit(bool(reg))
