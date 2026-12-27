import sys
sys.path.insert(0,'/home/tmp/claude-5720/s/220923667373/scratchpad/cx')
from drv import R, status
r=R('aec')
AH=open('ah.txt').read().strip()
NB='final<int>(self,de.wiesler.Classifier::#num_buckets)'
C='de.wiesler.Classifier::countClassOfSliceEq'
def sc(t,g=None): out=r.script(t,g); print(g,t[:60].replace('\n',' '),status(out),flush=True); return out
def ids(): return set(x for x,_ in r.goals())
def exhaust(g, rule, maxn=30):
    n=0
    while n<maxn:
        out=r.script(f'rule {rule} occ=0;', g)
        if any('ERR' in l for l in out): break
        n+=1
        gl=[x for x,_ in r.goals()]
        if g not in gl: g=max(gl)
    return g
def locset(g):
    for rule in ['elementOfIntersect','elementOfSetMinus','elementOfUnion']:
        g=exhaust(g,rule)
    sc('oss;\nmacro "split-prop";', g)
def cut(g,f):
    b=ids(); sc(f'cut "{f}";',g); new=sorted(ids()-b); return min(new),max(new)
r.raw('PRUNE 0\n')
sc('macro "simp-upd";\nrule impRight;\nmacro "split-prop";\nrule Definition_axiom_for_allElementsCounted_in_de_wiesler_Classifier on="self.allElementsCounted(values_0, begin, write, bucket_starts)";\nrule Definition_axiom_for_allElementsCounted_in_de_wiesler_Classifier;')
g=r.goals()[0][0]
T='final<de.wiesler.Tree>(self, de.wiesler.Classifier::#tree)'
SS='final<int[]>(self, de.wiesler.Classifier::#sorted_splitters)'
TT=f'final<int[]>({T}, de.wiesler.Tree::#tree)'
g,side=cut(g,f'!{T} = null & !{SS} = null & !{TT} = null')
sc('rule Class_invariant_axiom_for_de_wiesler_Classifier on="java.lang.Object::$inv(heap, self)";\nmacro "split-prop";',side)
for x in sorted(ids()-{g}):
    sc(f'rule Class_invariant_axiom_for_de_wiesler_Tree on="java.lang.Object::$inv(heap, {T})";\nmacro "split-prop";\ntryclose steps=500;',x)
main,side=cut(g,f'\\forall int b; (inInt(b) -> {C}({AH}, self, values_0, begin, write, b) = {C}(heap, self, values_0, begin, write, b))')
b0=ids()
sc(f'rule allRight;\nrule impRight;\ndependency on="{C}({AH}, self, values_0, begin, write, b_0)";\nrule impLeft;',side)
for x,st in r.goals():
    if x in b0: continue
    if st.startswith('==> !self = null &'):
        b1=ids(); sc('macro "split-prop";',x)
        for y,st2 in r.goals():
            if y in b1: continue
            if 'disjoint<' in st2:
                sc('rule disjointDefinition;\nrule equalityToElementOfRight;\nrule allRight;\nrule allRight;\noss;\nrule notRight;',y)
                locset(max(ids()-b1))
            else:
                sc('auto steps=3000;',y)
    else:
        sc('auto steps=3000;',x)
main,side=cut(main,f'bsum{{int b;}}(0, {NB}, select<int>({AH}, bucket_starts, arr(b))) = bsum{{int b;}}(0, {NB}, select<int>(heap, bucket_starts, arr(b)))')
sc('rule equal_bsum1;\nrule allRight;\nrule impRight;\nauto steps=10000;',side)
sc(f'rule applyEq on="bsum{{int b;}}(0, {NB}, select<int>({AH}, bucket_starts, arr(b)))" occ=1;\nrule hide_left formula="java.lang.Object::$inv(heap, self)";\nauto steps=20000;',main)
print(r.raw('SAVE /home/tmp/claude-5720/s/220923667373/scratchpad/cx/aecacc.proof\n'))
for l in r.raw('WIDTH 250\nLIST\n'): print(l[:250])
