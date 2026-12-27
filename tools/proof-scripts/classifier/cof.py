import sys
sys.path.insert(0,'/home/tmp/claude-5720/s/220923667373/scratchpad/cx')
from drv import R, status
from qfix import qfix
r=R('cof')
def sc(t,g=None): out=r.script(t,g); print(g,t[:70].replace('\n',' '),status(out),flush=True); return out
def ids(): return set(x for x,_ in r.goals())
def cut(g,f):
    b=ids(); sc(f'cut "{f}";',g); new=sorted(ids()-b); return min(new),max(new)
T='final<de.wiesler.Tree>(self, de.wiesler.Classifier::#tree)'
SS='final<int[]>(self, de.wiesler.Classifier::#sorted_splitters)'
r.raw('PRUNE 0\n')
sc('macro "simp-upd";\nrule impRight;\nmacro "split-prop";')
g=r.goals()[0][0]
TNB=f'final<int>({T}, de.wiesler.Tree::#num_buckets)'
NB='final<int>(self, de.wiesler.Classifier::#num_buckets)'
EB='final<boolean>(self, de.wiesler.Classifier::#equal_buckets)'
g,side=cut(g,f'!{T} = null & !{SS} = null & 2 <= {TNB} & {TNB} <= 512 & ({EB} = TRUE -> {TNB} <= 256) & {NB} = \\if ({EB} = TRUE) \\then (2 * {TNB}) \\else ({TNB})')
sc('rule Class_invariant_axiom_for_de_wiesler_Classifier on="java.lang.Object::$inv(heap, self)";\nmacro "split-prop";',side)
for x in sorted(ids()-{g}):
    sc(f'rule Class_invariant_axiom_for_de_wiesler_Tree on="java.lang.Object::$inv(heap, {T})";\nmacro "split-prop";\nauto steps=5000;',x)
for x in sorted(ids()-{g}):
    qfix(r, sc, ids, x)
for k in (0,1):
    v=f'select<int>(heap, {SS}, arr({k}))'
    g,side=cut(g,f'de.wiesler.Classifier::classifyLemma(heap, self, {v}) = TRUE')
    sc(f'rule Contract_axiom_for_classifyLemma_in_de_wiesler_Classifier on="de.wiesler.Classifier::classifyLemma(heap, self, {v})";\nauto steps=5000;',side)
    sc(f'rule Definition_axiom_for_classifyLemma_in_de_wiesler_Classifier on="de.wiesler.Classifier::classifyLemma(heap, self, {v})";',g)
    g=max(ids())
    sc(f'rule Definition_axiom_for_classOf_in_de_wiesler_Classifier on="de.wiesler.Classifier::classOf(heap, self, {v})";',g)
    g=max(ids())
sc('rule hide_left formula="java.lang.Object::$inv(heap, self)";',g)
for x in sorted(ids()):
    sc('auto steps=20000;',x)
for x in sorted(ids()):
    qfix(r, sc, ids, x)
for l in r.raw('WIDTH 250\nLIST\n'): print(l[:250])
print(r.raw('SAVE /home/tmp/claude-5720/s/220923667373/scratchpad/cx/cof.proof
'))
