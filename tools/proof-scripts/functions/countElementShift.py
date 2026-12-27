import sys,re; sys.path.insert(0,'/home/tmp/claude-5720/s/220923667373/scratchpad/mx2')
from lib import P
p=P(sys.argv[1])
for x in ['rule impRight;','macro "simp-upd";','macro "split-prop";',
          'rule allRight;','rule impRight;']: p.st(x)
print(p.rep('rule Definition_axiom_for_countElement_in_de_wiesler_Functions occ=0;',4))
p.st('oss;')
p.strat('CLASS_AXIOM_OPTIONS_KEY','CLASS_AXIOM_OFF')

p.st('rule equal_bsum5;')
for g,t in p.goals(): print('G',g,t[:500])
gs={g:t for g,t in p.goals()}
el=[g for g,t in gs.items() if '\\forall int i' in t][0]; ln=[g for g in gs if g!=el][0]
p.st('auto steps=20000;', ln)
p.st('rule allRight;', el)
p.hide_where('hide_right', lambda s: 'bsum' not in s.split('==>')[1])
p.st('rule impRight;')
s=p.show(); print(s[s.index('==>'):])
p.st('instantiate var=i with="i_0 - destPos";')
p.st('auto steps=20000;')
for g,t in p.goals(): print('LEFT',g,t[:800])
p.save('/home/tmp/claude-5720/s/220923667373/scratchpad/mx2/lem2.proof')
