import sys; sys.path.insert(0,'/home/tmp/claude-5720/s/220923667373/scratchpad/bp2')
from drv import R,status
I='rule Definition_axiom_for_isValidBucketPointer_in_de_wiesler_BucketPointers'
def finish_neq(r, g, log=print):
    b2={x for x,_ in r.goals()} - {g}
    log(status(r.script('instantiate var=b with="b_0";', g)))
    g=[x for x,s in r.goals() if x not in b2][0]
    log(status(r.script(I+' on="de.wiesler.BucketPointers::isValidBucketPointer(store(?, ?, ?, ?), self, ?)" occ=1;', g)))
    g=[x for x,s in r.goals() if x not in b2][0]
    log(status(r.script(I+' on="de.wiesler.BucketPointers::isValidBucketPointer(heap, self, ?)" occ=1;', g)))
    g=[x for x,s in r.goals() if x not in b2][0]
    log(status(r.script('oss;\nauto steps=30000;', g)))
    return [x for x,s in r.goals() if x not in b2]
def forall_case(r, g, log=print):
    before={x for x,_ in r.goals()}
    log(status(r.script('cut "b_0 = bucket";', g)))
    new=[(x,s) for x,s in r.goals() if x not in before]
    neq=[x for x,s in new if s.startswith('==> b_0 = bucket')][0]
    eq=[x for x,s in new if x!=neq][0]
    log(status(r.script('auto steps=3000;', eq)))
    b2={x for x,_ in r.goals()}-{neq}
    log(status(r.script('auto steps=20000;', neq)))
    rest=[]
    for x in [x for x,s in r.goals() if x not in b2]:
        rest+=finish_neq(r,x,log)
    return rest
