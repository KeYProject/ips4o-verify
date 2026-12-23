import sys
sys.path.insert(0,'/home/tmp/claude-5720/s/220923667373/scratchpad/cl2')
from drv import R, status
r=R(sys.argv[1])
T='final<de.wiesler.Tree>(self, de.wiesler.Classifier::#tree)'
SS='final<int[]>(self, de.wiesler.Classifier::#sorted_splitters)'
TT=f'final<int[]>({T}, de.wiesler.Tree::#tree)'
F=f'!{T} = null & !{SS} = null & !{TT} = null & final<int[]>({T}, de.wiesler.Tree::#sorted_splitters) = {SS} & java.lang.Object::$inv(heap, {T})'
def sc(t,g): out=r.script(t,g); print(g,t[:50].replace('\n',' '),status(out),flush=True); return out
def ids(): return set(x for x,_ in r.goals())
def prepare(g):
    b=ids()-{g}
    sc(f'cut "{F}";', g)
    while True:
        fs=[x for x,s in r.goals() if x not in b and s.startswith('==> !self.tree = null &')]
        if not fs: break
        sc('rule Class_invariant_axiom_for_de_wiesler_Classifier on="java.lang.Object::$inv(heap, self)";\nmacro "split-prop";', fs[0])
        for x,s in r.goals():
            if x not in b and 'F' and x!=fs[0] and 'self.tree.$inv' in r.show(x).split('==>')[0] and ' !self.tree = null & ' not in s and 'self.sorted_splitters = null, self.tree = null' in s:
                sc(f'rule Class_invariant_axiom_for_de_wiesler_Tree on="java.lang.Object::$inv(heap, {T})";\nmacro "split-prop";\ntryclose steps=500;', x)
        break
    return [x for x in ids() if x not in b]
if __name__=='__main__':
    sc('macro "simp-upd";\nrule impRight;\nmacro "split-prop";', None)
    for g in sorted(ids()):
        print('left', prepare(g))
    print(r.raw('PROP CLASS_AXIOM_OPTIONS_KEY CLASS_AXIOM_OFF\n'))
    for g in sorted(ids()):
        sc('auto steps=40000;', g)
    print(r.raw('LIST\n'))
