from lem import *
def partB(g):
    O={x for x,_ in p.goals()}-{g}
    p.appat('Definition_axiom_for_isClassOfSlice_in_de_wiesler_Classifier','R','.*isClassOfSlice.*','.*isClassOfSlice.*',g=g); g=nx(p,O)[0]
    p.appat('Definition_axiom_for_isClassOfSlice_in_de_wiesler_Classifier','L',r'.*isClassOfSlice\(values.*','.*isClassOfSlice.*',g=g); g=nx(p,O)[0]
    p.appat('Definition_axiom_for_isClassOfSlice_in_de_wiesler_Classifier','L',r'.*isClassOfSlice\(buffer.*','.*isClassOfSlice.*',g=g); g=nx(p,O)[0]
    p.st('oss;',g); g=nx(p,O)[0]
    p.appat('applyEq','L',r'.*offset <= i.*',r'^addJint\(offset, len\)$',g=g); g=nx(p,O)[0]
    p.st('rule allRight;',g); g=nx(p,O)[0]
    p.st('rule impRight;',g); g=nx(p,O)[0]
    p.rep('rule andLeft;',5)
    g=nx(p,O)[0]
    sk=re.search(r'\b(i_\d+)\b', p.show(g).split('==>')[1]).group(1)
    def I(rx,t,g):
        p.inst('allLeft','L',rx,{'t':t.replace('I',sk)},g=g); return nx(p,O)[0]
    h1,u1=cutshow(p,g,'%s < head_stop'%sk)
    # u1: i_0 >= head_stop ; h1 : i_0 < head_stop in antecedent? cutshow returns (show=formula in succedent, use=in antecedent)
    # case A: i_0 < head_stop  (use branch u1)
    gA=I(r'start <= i & i < head_stop','I',u1)
    gA=I(r'offset <= i','offset + (I - start)',gA)
    p.hide('L', r'^\\forall', g=gA); gA=nx(p,O)[0] if len(nx(p,O))==2 else gA
    res={}
    for name,gg,imps in []: pass
    gA=[x for x in nx(p,O) if x!=h1][0]
    gA=implprem(p,gA,r'.*start <= %s & %s < head_stop.*'%(sk,sk)); print('A1',gA)
    gA=implprem(p,gA,r'.*offset <= offset \+.*'); print('A2',gA)
    print(closefocus(p,gA,r'classOf|values\[%s\] ='%sk))
    return h1
def partB2(h1):
    O={x for x,_ in p.goals()}-{h1}
    sk=re.search(r'\b(i_\d+)\b', p.show(h1).split('==>')[1]).group(1)
    def I(rx,t,g):
        O2={x for x,_ in p.goals()}-{g}
        p.inst('allLeft','L',rx,{'t':t.replace('I',sk)},g=g); return nx(p,O2)[0]
    h2,u2=cutshow(p,h1,'%s < tail_start'%sk)
    gB=I(r'head_stop <= i & i < tail_start','I',u2)
    O2={x for x,_ in p.goals()}-{gB}
    p.hide('L', r'^\\forall', g=gB); gB=nx(p,O2)[0]
    gB=implprem(p,gB,r'.*head_stop <= %s & %s < tail_start.*'%(sk,sk)); print('B1',gB)
    print('B', closefocus(p,gB,r'classOf'))
    gC=I(r'tail_start <= i & i < stop','I',h2)
    gC=I(r'offset <= i','offset + (head_stop - start) + (I - tail_start)',gC)
    O2={x for x,_ in p.goals()}-{gC}
    p.hide('L', r'^\\forall', g=gC); gC=nx(p,O2)[0]
    gC=implprem(p,gC,r'.*tail_start <= %s & %s < stop.*'%(sk,sk)); print('C1',gC)
    gC=implprem(p,gC,r'.*offset <= offset \+.*'); print('C2',gC)
    print('C', closefocus(p,gC,r'classOf|values\[%s\] ='%sk))
