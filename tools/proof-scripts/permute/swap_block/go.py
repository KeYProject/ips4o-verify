import sys; sys.path.insert(0, '/home/tmp/claude-5720/s/220923667373/scratchpad/wjS2-tmp/py')
from lib2 import *
from lib import _split_formulas, _norm
from lib2 import _target, forms, tail, TRIV
p=P(sys.argv[1])
GO=[int(x) for x in sys.argv[3].split(",")] if len(sys.argv)>3 else []
exec(open("/home/tmp/claude-5720/s/220923667373/scratchpad/wjS2-tmp/solhdr.py").read())
exec(open(sys.argv[2]).read())
