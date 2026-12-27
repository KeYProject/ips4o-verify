import sys,re
sys.path.insert(0,'/home/tmp/claude-5720/s/220923667373/scratchpad/cx')
from drv import R
r=R(sys.argv[1])
for g in map(int, sys.argv[2:]):
    t='\n'.join(r.raw(f'WIDTH 100000\nSHOW {g}\n'))
    ante,succ=t.split('\n==>\n',1)
    s=re.sub(r'\s+',' ',succ)
    keys=re.findall(r'(?:\{|\|\| ?\(?)\s*([A-Za-z_][A-Za-z_0-9]*):=',s)
    i=s.rfind('} ')
    print('=====',g,'| upd vars:',' '.join(k for k in keys if not k.startswith('_'))[:300])
    print('  OBL:', s[i+1:][:700] if i>0 else s[-700:])
