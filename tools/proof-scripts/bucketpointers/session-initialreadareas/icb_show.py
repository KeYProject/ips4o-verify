# ---- show branch: induction
b1={x for x,_ in p.goals()}-{show}
p.st('rule auto_int_induction_geqZero;',show)
ind=new(b1); base,stp,stn=ind[0],ind[1],ind[2]
print('IND',base,stp,stn)
# negative step
p.st('rule impRight;',stn); g=max(new(b1))
p.st('auto steps=5000;',g)
print('after neg', new(b1))
def BA0(): 
    return None
# base
def cutf(stmt, proof, g):
    bb={x for x,_ in p.goals()}-{g}
    p.st('cut "%s";'%stmt, g)
    nw=[x for x,_ in p.goals() if x not in bb]
    key=re.sub(r'final<\w+>\(self, de\.wiesler\.BucketPointers::#(\w+)\)', r'self.\1', stmt).replace(' ','')
    shs=[x for x in nw if key in p.show(x).split('==>')[1].replace(' ','').replace('\n','')]
    assert len(shs)==1, (shs,key)
    sh=shs[0]
    use=[x for x in nw if x!=sh][0]
    p.hide('R','countClassOfSliceEq',sh)
    p.g=lambda: [x for x,_ in p.goals() if x not in bb and x!=use][0]
    proof(p.g())
    left=[x for x,_ in p.goals() if x not in bb and x!=use]
    if left: raise SystemExit('cutf open %s %s'%(left,stmt[:60]))
    return use
def pr_ba0(g):
    p.appat('Definition_axiom_for_blockAligned_in_de_wiesler_Buffers','R','.','de\\.wiesler\\.Buffers::blockAligned\\(0\\)', g)
    p.st('auto steps=2000;', p.g())
g=cutf('de.wiesler.Buffers::blockAligned(0) = 0', pr_ba0, base)
def pr_bs0(g):
    p.appat('Definition_axiom_for_bucketStart_in_de_wiesler_BucketPointers','R','.','de\\.wiesler\\.BucketPointers::bucketStart\\(self, 0\\)', g)
    p.st('rule Class_invariant_axiom_for_de_wiesler_BucketPointers occ=0;', p.g())
    p.st('auto steps=5000;', p.g())
g=cutf('%s = 0'%BS('0'), pr_bs0, g)
p.g=lambda: [x for x in new(b1) if x!=stp][0]
p.st('rule impRight;',g); g=p.g(); p.st('rule allRight;',g); g=p.g()
p.appat('Definition_axiom_for_countClassOfSliceEq_in_de_wiesler_Classifier','R','.','classifier\\.countClassOfSliceEq\\(values, begin, addJint.*', g)
p.st('auto steps=10000;',p.g())
print('after base', new(b1))
# ---- positive step
b3={x for x,_ in p.goals()}-{stp}
p.g=lambda: new(b3)[0]
p.st('rule impRight;',stp)
p.rep('rule andLeft occ=0;')
p.st('rule impRight;')
p.rep('rule andLeft occ=0;')
p.st('rule allRight;')
p.st('rule impRight;')
p.implprem('0 <= iv_0', steps='auto steps=3000;')
p.st('instantiate var=el with="el_0" hide;')
p.hide('R','moduloInt\\(bsum')
exec(open('/home/tmp/claude-5720/s/220923667373/scratchpad/bx/icb_step.py').read())
