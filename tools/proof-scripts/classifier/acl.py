import sys, re, time, subprocess
sys.path.insert(0,'/home/tmp/claude-5720/s/220923667373/scratchpad/cl2')
from drv import R, status
r=R('acl')
T='final<de.wiesler.Tree>(self, de.wiesler.Classifier::#tree)'
SS='final<int[]>(self, de.wiesler.Classifier::#sorted_splitters)'
AH=open('/home/tmp/claude-5720/s/220923667373/scratchpad/cl2/ah.txt').read().strip()
def sc(t,g=None):
    out=r.script(t,g); print(g, status(out), flush=True); return out
def prop(k,v): print(r.raw(f'PROP {k} {v}\n'))
def goals(): return r.goals()
def find(pred):
    return [g for g,s in goals() if pred(s)]
sc('macro "simp-upd";\nrule impRight;\nmacro "split-prop";')
prop('CLASS_AXIOM_OPTIONS_KEY','CLASS_AXIOM_DELAYED')
sc(f'cut "final<int[]>({T}, de.wiesler.Tree::#sorted_splitters) = {SS} & !{T} = null & !{SS} = null & !final<int[]>({T}, de.wiesler.Tree::#tree) = null & java.lang.Object::$inv(heap, {T})";')
g=find(lambda s: 'self.tree.sorted_splitters = self.sorted_splitters &' in s)[0]
sc('rule hide_right on="self.classify(value) = ?";\nauto steps=10000;', g)
prop('CLASS_AXIOM_OPTIONS_KEY','CLASS_AXIOM_OFF')
def main(): 
    gs=goals(); assert len(gs)==1, gs; return gs[0][0]
sc(f'cut "de.wiesler.Classifier::classifyLemma({AH}, self, value) = TRUE";', main())
g=find(lambda s: 'classifyLemma(value) @heap' in s.split('==>')[1][:200] if '==>' in s else False)
g=[x for x,s in goals() if re.match(r'==> self.classifyLemma\(value\) @heap', s)][0]
sc('rule hide_right on="self.classify(value) = ?";\nrule Contract_axiom_for_classifyLemma_in_de_wiesler_Classifier on="de.wiesler.Classifier::classifyLemma(anon(?, ?, ?), self, value)";\nauto steps=20000;', g)
sc('cut "self.classifyLemma(value) = TRUE";', main())
g=[x for x,s in goals() if s.startswith('==> self.classifyLemma(value) = TRUE')][0]
sc('rule hide_right on="self.classify(value) = ?";\nrule Contract_axiom_for_classifyLemma_in_de_wiesler_Classifier on="self.classifyLemma(value)";\nauto steps=20000;', g)
sc('rule Definition_axiom_for_classifyLemma_in_de_wiesler_Classifier on="self.classifyLemma(value)";', main())
sc('rule Definition_axiom_for_classifyLemma_in_de_wiesler_Classifier on="de.wiesler.Classifier::classifyLemma(anon(?, ?, ?), self, value)";', main())
sc(f'cut "de.wiesler.Tree::classify({AH}, {T}, value) = de.wiesler.Tree::classify(heap, {T}, value)";', main())
g=[x for x,s in goals() if s.startswith('==> self.tree.classify(value) @heap')][0]
sc('rule hide_right on="self.classify(value) = ?";\nauto steps=10000;', g)
print('\n'.join(r.raw('WIDTH 250\nLIST\n')))
