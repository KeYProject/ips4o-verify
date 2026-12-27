"""gen_wiki.py <replay log> <output.md>: per-contract status table for the wiki page Contract-Status.
Run from the root of the worktree the log was made in (needs the branch origin/main for the contract lists)."""
import gzip, os, re, subprocess, collections, sys
LOG, OUT = sys.argv[1:3]
W16 = REPO = os.getcwd()
def git(*a): return subprocess.check_output(('git', '-c', 'core.quotepath=off') + a, text=True)
MAIN = 'origin/main'
# contracts of `main` that have no proof on `main` either: out of scope
OUT_OF_SCOPE = ('Tree::classify(int)].JML accessible', 'Tree::build(int,[I,int,int)')
# model method on `main`, ordinary (normal_behavior) method on `unify-src`
RENAMED = {'classOfFirstSplitters()].JML model_behavior': ('model_behavior', 'normal_behavior')}

def norm(f):
    """KeY versions encode file names differently ([I vs (I)"""
    return f.replace('[', '(').replace(']', ')')

def fn(c):
    c = c.replace('$inv', '<inv>')
    for a, b in (('::', '__'), ('<', '_'), ('>', '_'), ('\\', '_')):
        c = c.replace(a, b)
    return norm(c) + '.proof'

all_c = [l.rstrip('\n') for l in git('show', MAIN + ':contracts/all.txt').splitlines() if l.strip()]
ctor = set(l.strip() for l in git('show', MAIN + ':contracts/constructors.txt').splitlines() if l.strip())
main_proofs = collections.defaultdict(list)
for p in git('ls-tree', '-r', '--name-only', '-z', MAIN).split('\0'):
    if not p.endswith('.proof'): continue
    main_proofs[norm(p.rsplit('/', 1)[1])].append(p)

# replay results for unify-src (HEAD) keyed by file basename -> list of (dir, result, javaSemantics)
res = collections.defaultdict(list)
for l in open(LOG):
    if '|' not in l:
        continue
    r, p = l.rstrip('\n').split(' | ', 1)
    closed = 'closed 0' in r
    full = os.path.join(W16, p)
    if os.path.exists(full):
        t = open(full, errors='replace').read(12000)
    else:  # stored gzipped; a missing proof is an error, not 'legacy settings'
        t = gzip.open(full + '.gz', 'rt', errors='replace').read(12000)
    js = ('intRules:javaSemantics' in t) and ('JavaCard:off' in t)
    res[norm(p.rsplit('/', 1)[1])].append((p.rsplit('/', 1)[0], closed, js, r.strip()))

def parse(c):
    m = re.match(r'(?:de\.wiesler\.)?(\w+)\[(.*)\]\.JML (.*)\.(\d+)$', c)
    cls, sig, kind, n = m.groups()
    sig = sig.replace('de.wiesler.', '').replace('java.lang.', '')
    sig = sig.replace('Object::<inv>', '<inv>')
    short = {'operation contract': 'op', 'accessible clause': 'acc', 'block contract': 'block'}
    k = kind
    kind_s = ('model ' if kind.startswith('model') else 'normal ' if kind.startswith('normal') else '') + \
        ('operation contract' if 'operation contract' in kind else 'accessible clause' if 'accessible' in kind else 'block contract')
    return cls, sig, kind_s + ('.' + n if n != '0' else ''), 'block' in kind

rows = []
stat = collections.Counter()
for i, c in enumerate(all_c, 1):
    cls, sig, kind, isblock = parse(c)
    f = fn(c)
    on_main = f in main_proofs
    if isblock:
        main_s = 'inline (forbidden as standalone)'
        uni_s = 'inline'
        cat = 'block'
    else:
        if c in ctor:
            main_s = 'proof (constructor check)' if on_main else 'no proof file'
        else:
            main_s = 'proof file' if on_main else 'no proof file'
        rr = res.get(f, [])
        note = ''
        for k, (x, y) in RENAMED.items():
            if k in c and not rr:
                rr = res.get(f.replace(x, y), []); note = ' (as `%s`; no longer a model method on `unify-src`)' % y
        if not rr:
            uni_s = 'no proof'
            cat = 'open'
        else:
            js_closed = [x for x in rr if x[1] and x[2]]
            any_closed = [x for x in rr if x[1]]
            if js_closed:
                uni_s = 'closed' + note
                cat = 'closed'
            elif any_closed:
                uni_s = 'closed, legacy settings (not counted)'
                cat = 'legacy'
            else:
                uni_s = 'open (proof stale)'
                cat = 'stale'
    if cat in ('open', 'stale') and any(o in c for o in OUT_OF_SCOPE):
        uni_s += (', out of scope: the contract no longer exists (`build` is iterative now); its replacement `Tree::build([I)` is proved'
                  if '::build' in c else ', out of scope'); stat['oos'] += 1
    stat[cat] += 1
    rows.append((i, cls, sig, kind, main_s, uni_s, cat, c in ctor))

icon = {'closed': '✅', 'legacy': '⚠️', 'stale': '❌', 'open': '❌', 'block': '➖'}

def esc(s):
    return s.replace('|', '\\|')

out = []
out.append('# Contract status: `main` vs `unify-src`\n')
out.append('Generated from `contracts/all.txt` on `main` (349 contracts) and a full replay of all proof files on `unify-src` '
           '(commit `%s`) with the Makefile-generated `java-constr` copies in place.\n' %
           subprocess.check_output(['git', '-C', W16, 'rev-parse', '--short', 'HEAD']).decode().strip())
out.append('## Legend\n')
out.append('* **main** – what `main` has for the contract. *proof file* = a `.proof` file exists on `main` (its replay was **not** re-checked here). '
           '*inline* = block contract; `main`\'s `make check` forbids it (`contracts/ignore.txt`) because it is proved inside the enclosing operation contract. '
           '*constructor check* = in `contracts/constructors.txt`; forbidden in the method check and checked in its own step against the generated `java-constr` source.')
out.append('* **unify-src** – result of `key-cli replay` on the proof file(s) of that contract on `unify-src`.')
out.append('  * ✅ closed = replays closed under `intRules:javaSemantics` and `JavaCard:off` (the only settings that count; `JavaCard:on` assumes array lengths <= 32767, which contradicts the Buffers invariant)')
out.append('  * ⚠️ closed, legacy settings = replays closed but under other arithmetic settings or removed taclets; does **not** count')
out.append('  * ❌ = proof file does not replay (stale) or missing')
out.append('  * ➖ inline = block contract, covered by the operation contract that contains it\n')
n_nb = sum(1 for r in rows if r[6] != 'block')
out.append('## Summary\n')
out.append('| | count |')
out.append('|---|---:|')
out.append('| contracts in `main`/`contracts/all.txt` | %d |' % len(rows))
out.append('| block contracts (inline, forbidden as standalone) | %d |' % stat['block'])
out.append('| contracts needing a proof | %d |' % n_nb)
out.append('| ✅ closed under `javaSemantics` + `JavaCard:off` on `unify-src` | %d |' % stat['closed'])
out.append('| ⚠️ closed only under legacy settings | %d |' % stat['legacy'])
out.append('| ❌ stale or missing | %d (%d of them out of scope: `main` has no proof) |' % (stat['stale'] + stat['open'], stat['oos']))
out.append('')
out.append('### By class\n')
out.append('| class | needing proof | ✅ closed | ⚠️ legacy | ❌ open |')
out.append('|---|---:|---:|---:|---:|')
bycls = collections.OrderedDict()
for r in rows:
    if r[6] == 'block':
        continue
    d = bycls.setdefault(r[1], collections.Counter())
    d['n'] += 1
    d[r[6]] += 1
tot = collections.Counter()
for k, d in bycls.items():
    out.append('| %s | %d | %d | %d | %d |' % (k, d['n'], d['closed'], d['legacy'], d['stale'] + d['open']))
    tot.update(d)
out.append('| **total** | **%d** | **%d** | **%d** | **%d** |' % (tot['n'], tot['closed'], tot['legacy'], tot['stale'] + tot['open']))
out.append('')

out.append('## All contracts (non-block)\n')
out.append('| # | class | contract | kind | main | unify-src |')
out.append('|--:|---|---|---|---|---|')
for r in rows:
    if r[6] == 'block':
        continue
    out.append('| %d | %s | `%s` | %s | %s | %s %s |' % (r[0], r[1], esc(r[2]), r[3], r[4], icon[r[6]], r[5]))
out.append('')

out.append('## Block contracts (forbidden as standalone checks on `main`)\n')
bl = collections.OrderedDict()
for r in rows:
    if r[6] == 'block':
        bl.setdefault((r[1], r[2]), 0)
        bl[(r[1], r[2])] += 1
out.append('| class | method | block contracts |')
out.append('|---|---|---:|')
for (cls, sig), n in bl.items():
    out.append('| %s | `%s` | %d |' % (cls, esc(sig), n))
out.append('')

# contracts only on unify-src
out.append('## Contracts that exist only on `unify-src` (new helper lemmas)\n')
order = [l.strip() for l in open(REPO + '/contract-order.txt') if l.strip() and not l.startswith('#')]
extra = [c for c in order if c.replace('$inv', '<inv>') not in set(all_c)]
out.append('| class | contract | unify-src |')
out.append('|---|---|---|')
for c in extra:
    cls, sig, kind, isb = parse(c)
    f = fn(c)
    rr = res.get(f, [])
    ok = [x for x in rr if x[1] and x[2]]
    out.append('| %s | `%s` (%s) | %s |' % (cls, esc(sig), kind, '✅ closed' if ok else '❌ open'))
out.append('')
open(OUT, 'w').write('\n'.join(out))
print(stat, len(extra))
