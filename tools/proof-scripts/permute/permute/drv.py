import os, time, re, sys
B='/home/tmp/claude-5720/s/220923667373/scratchpad/w6-permute-tmp/n'
MARK=re.compile(r'^(END|READY|SAVED|NO CONTRACT)')
class R:
    def __init__(s, tag):
        s.tag=tag; s.fifo=f'{B}/fifo_{tag}'; s.out=f'{B}/ro_{tag}.txt'; s.f=open(s.out); s.f.seek(0,2)
    def raw(s, text, timeout=6000):
        s.f.read()
        with open(s.fifo,'w') as f: f.write(text if text.endswith('\n') else text+'\n')
        t=time.time(); buf=''; res=[]
        while True:
            c=s.f.read()
            if c:
                buf+=c; ls=buf.split('\n'); buf=ls.pop()
                for l in ls:
                    if MARK.match(l): return res
                    res.append(l)
            else: time.sleep(0.01)
            if time.time()-t>timeout: raise Exception('timeout')
    def script(s, text, goal=None):
        pre=f'SEL {goal}\n' if goal is not None else ''
        return s.raw(pre+text+'\nGO\n')
    def goals(s):
        r=s.raw('LIST\n')
        return [(int(l.split()[1]),'') for l in r if l.startswith('GOAL ')]
    def goalsfull(s):
        r=s.raw('WIDTH 100000\nLIST\n'); s.raw('WIDTH 300\nLIST\n')
        return [(int(l.split(' ',2)[1]),l.split(' ',2)[2]) for l in r if l.startswith('GOAL ')]
    def show(s,g): return '\n'.join(s.raw(f'SHOW {g}\n'))
def status(r):
    return [l for l in r if l.startswith(('OK','SCRIPT ERR','OPEN'))][:3]
