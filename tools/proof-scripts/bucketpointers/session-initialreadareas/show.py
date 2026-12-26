import sys; sys.path.insert(0,'/home/tmp/claude-5720/s/220923667373/scratchpad/bx')
from lib import P
p=P(sys.argv[1])
for g in sys.argv[2:]: print('=====',g); print(p.show(int(g)))
