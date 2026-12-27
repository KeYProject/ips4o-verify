import sys,re; sys.path.insert(0,'/home/tmp/claude-5720/s/220923667373/scratchpad/mx')
from lib import P
p=P(sys.argv[1]); out=sys.argv[2]; steps=sys.argv[3] if len(sys.argv)>3 else '50000'
gs=p.goals(); print('OPEN at load',len(gs))
for g,t in gs: print('G',g,t[:300])
for g,t in gs: p.st('auto steps=%s;'%steps, g, fail=False)
for g,t in p.goals(): print('LEFT',g,t[:600])
p.save(out)
