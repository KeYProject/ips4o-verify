import sys,re; sys.path.insert(0,'/home/tmp/claude-5720/s/220923667373/scratchpad/mx2')
from lib import P
p=P(sys.argv[1]); out=sys.argv[2]
p.st('macro "symbex";')
for g,t in p.goals():
    s=p.show(g); ant,suc=s.split('==>',1)
    if 'countElementShift' in ant:
        print('POST goal',g)
        p.st('rule Definition_axiom_for_countElementShift_in_de_wiesler_Functions;', g)
        p.strat('CLASS_AXIOM_OPTIONS_KEY','CLASS_AXIOM_OFF')
        p.st('auto steps=15000;', None, fail=False)
        p.strat('CLASS_AXIOM_OPTIONS_KEY','CLASS_AXIOM_DELAYED')
    elif 'countElementShift' in suc:
        print('ASSERT goal',g)
        p.st('rule Contract_axiom_for_countElementShift_in_de_wiesler_Functions;', g)
        p.strat('CLASS_AXIOM_OPTIONS_KEY','CLASS_AXIOM_OFF')
        p.st('auto steps=15000;', None, fail=False)
        p.strat('CLASS_AXIOM_OPTIONS_KEY','CLASS_AXIOM_DELAYED')
    else:
        p.st('auto steps=15000;', g, fail=False)
    print('after',g,'open',len(p.goals()))
for rnd in range(4):
    gs=p.goals()
    if not gs: break
    for g,t in gs: p.st('auto steps=20000;', g, fail=False)
    print('round',rnd,len(gs),'->',len(p.goals()))
    if len(p.goals())>=len(gs) and rnd>0: break
for g,t in p.goals(): print('LEFT',g,t[:600])
p.save(out)
