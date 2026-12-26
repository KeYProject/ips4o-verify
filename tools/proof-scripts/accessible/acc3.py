import sys,re; sys.path.insert(0,'/home/tmp/claude-5720/s/220923667373/scratchpad/mx')
from lib import P
p=P(sys.argv[1]); name=sys.argv[2]; out=sys.argv[3]; cutf=sys.argv[4]; steps=sys.argv[5] if len(sys.argv)>5 else '20000'
for x in ['rule impRight;','macro "simp-upd";','macro "split-prop";']: p.st(x)
n=p.rep('rule Definition_axiom_for_%s_in_de_wiesler_Sorter occ=0;'%name,4)
p.st('rule Definition_axiom_for_isValidBucketStarts_in_de_wiesler_Functions occ=0;')
p.st('rule Definition_axiom_for_isSortedSliceTransitive_in_de_wiesler_Functions occ=0;')
p.st('oss;')
p.st('rule equivAllRight;')
p.st('rule allRight;')
p.hide_where('hide_right', lambda s: '\\forall int b' not in s.split('==>')[1])
p.strat('CLASS_AXIOM_OPTIONS_KEY','CLASS_AXIOM_OFF')
before={g for g,_ in p.goals()}
g0=p.g()
p.st('cut "%s";'%cutf, g0)
new=[(g,t) for g,t in p.goals() if g not in before or g==g0]
print('NEW',[g for g,_ in new])
# show branch: the cut formula in succedent -> it's the goal whose succedent is longer? identify by antecedent check
shows=[]; uses=[]
for g,t in new:
    full=p.show(g); ant,suc=full.split('==>',1)
    (shows if '->' in suc.split('\n')[1:3].__str__() or suc.count('->')>ant.count('->') else uses).append(g)
print('SHOW',shows,'USE',uses)
for g in shows: p.st('auto steps=%s;'%steps, g)
p.strat('DEP_OPTIONS_KEY','DEP_ON')
for g in uses: p.st('auto steps=%s;'%steps, g)
for g,t in p.goals(): print('LEFT',g,t[:1500])
p.save(out)
