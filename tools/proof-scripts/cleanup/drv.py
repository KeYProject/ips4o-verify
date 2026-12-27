import os, time, re, sys
B='/home/tmp/claude-5720/s/220923667373/scratchpad/wjD-tmp/n5'
MARK=re.compile(r'^(END|READY|SAVED|NO CONTRACT)')
class R:
    def __init__(s, tag):
        s.tag=tag; s.fifo=f'{B}/fifo_{tag}'; s.out=f'{B}/ro_{tag}.txt'
    def _count(s):
        return sum(1 for l in open(s.out) if MARK.match(l))
    def raw(s, text, timeout=3000):
        n=s._count()
        with open(s.fifo,'w') as f: f.write(text if text.endswith('\n') else text+'\n')
        t=time.time()
        while s._count()<=n:
            time.sleep(0.5)
            if time.time()-t>timeout: raise Exception('timeout')
        lines=open(s.out).read().split('\n')
        c=0; res=[]
        for l in lines:
            if MARK.match(l):
                c+=1; continue
            if c>=n: res.append(l)
        return res
    def script(s, text, goal=None):
        pre=f'SEL {goal}\n' if goal is not None else ''
        return s.raw(pre+text+'\nGO\n')
    def goals(s):
        r=s.raw('WIDTH 100000\nLIST\n')
        gs=[]
        for l in r:
            m=re.match(r'GOAL (\d+) (.*)',l)
            if m: gs.append((int(m.group(1)),m.group(2)))
        return gs
    def show(s,g): return '\n'.join(s.raw(f'SHOW {g}\n'))
def status(r):
    return [l for l in r if l.startswith(('OK','SCRIPT ERR','OPEN'))][:3]
