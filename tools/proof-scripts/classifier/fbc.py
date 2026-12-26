import sys,re
sys.path.insert(0,'/home/tmp/claude-5720/s/220923667373/scratchpad/cx')
from drv import R, status
from qfix import qfix
r=R('fb')
def sc(t,g=None): out=r.script(t,g); st=status(out); print(g,t[:70].replace('\n',' '),st,flush=True); return out
def ids(): return set(x for x,_ in r.goals())
def cut(g,f):
    b=ids(); sc(f'cut "{f}";',g); new=sorted(ids()-b); return min(new),max(new)
def prop(k,v): r.raw(f'PROP {k} {v}\n')
BB='final<int[]>(buffers, de.wiesler.Buffers::#buffer)'
BI='final<int[]>(buffers, de.wiesler.Buffers::#indices)'
BN='final<int>(buffers, de.wiesler.Buffers::#num_buckets)'
U=re.search(r'union[^(]*',open('/home/tmp/claude-5720/s/220923667373/scratchpad/cx/ah.txt').read()).group(0)
LOCS=(f'{U}({U}({U}(arrayRange(bucket_starts, 0, moduloInt(-1 + {BN})), arrayRange(values, write, moduloInt(-1 + i))), '
      f'arrayRange({BB}, 0, moduloInt(-1 + moduloInt({BN} * 256)))), arrayRange({BI}, 0, moduloInt(-1 + {BN})))')
LH=f'anon(heap, {LOCS}, anon_heap_LOOP_0<<anonHeapFunction>>)'
T='final<de.wiesler.Tree>(self, de.wiesler.Classifier::#tree)'
SS='final<int[]>(self, de.wiesler.Classifier::#sorted_splitters)'
TT=f'final<int[]>({T}, de.wiesler.Tree::#tree)'
NB='final<int>(self, de.wiesler.Classifier::#num_buckets)'
PRE=f'!{T} = null & !{SS} = null & !{TT} = null & !{BB} = null & !{BI} = null & 2 <= {NB} & {NB} <= 512 & {BB}.length = 131072 & {BI}.length = 512'
def prelude():
    r.raw('PRUNE 0\n')
    sc('macro "simp-upd";\nrule impRight;\nmacro "split-prop";')
    g=r.goals()[0][0]
    g,side=cut(g,PRE)
    b=ids()
    sc('rule Class_invariant_axiom_for_de_wiesler_Classifier on="java.lang.Object::$inv(heap, self)";\nrule Class_invariant_axiom_for_de_wiesler_Buffers on="java.lang.Object::$inv(heap, buffers)";\nmacro "split-prop";',side)
    for x in sorted(ids()-{g}):
        sc(f'rule Class_invariant_axiom_for_de_wiesler_Tree on="java.lang.Object::$inv(heap, {T})";\nmacro "split-prop";\nauto steps=5000;',x)
    for x in sorted(ids()-{g}):
        qfix(r, sc, ids, x)
    return g
