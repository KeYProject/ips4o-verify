import sys,re; sys.path.insert(0,'/home/tmp/claude-5720/s/220923667373/scratchpad/bx')
from lib import P
p=P(sys.argv[1])
p.st('auto steps=300000;')
print('NGOALS', len(p.goals()))
for g,t in p.goals(): print('LEFT',g,t[:300])
p.save('/home/tmp/claude-5720/s/220923667373/scratchpad/bx/ctor_wip.proof')
