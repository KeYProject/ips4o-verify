import os,time,re,sys
B='/home/tmp/claude-5720/s/220923667373/scratchpad/w6-samplesort-tmp/n'
MARK=re.compile(r'^(END|READY|SAVED|NO CONTRACT)')
class P:
    def __init__(s,tag):
        s.fifo=f'{B}/fifo_{tag}'; s.out=f'{B}/ro_{tag}.txt'; s.v=True
        while not any(l.startswith('READY') for l in open(s.out,errors='replace')): time.sleep(1)
        s.pos=os.path.getsize(s.out)
    def raw(s,text,timeout=3000):
        s.pos=os.path.getsize(s.out)
        with open(s.fifo,'w') as f: f.write(text.rstrip('\n')+'\n')
        t=time.time(); buf=''
        n=text.count('WIDTH'); 
        with open(s.out,errors='replace') as f:
            f.seek(s.pos)
            while True:
                x=f.read()
                if x:
                    buf+=x; ls=buf.split('\n')
                    for i,l in enumerate(ls[:-1]):
                        if MARK.match(l):
                            r=ls[:i]
                            if l.startswith('ERR'): 
                                r.append(l); time.sleep(.05)
                            return r
                else: time.sleep(.03)
                if time.time()-t>timeout: raise Exception('timeout')
    def goals(s):
        return [int(l.split()[1]) for l in s.raw('WIDTH 10\nLIST') if l.startswith('GOAL ')]
    def script(s,x,g): return s.raw(f'SEL {g}\n{x}\nGO')
    def F(s,g,side='R'): return [l[2:] for l in s.raw(f'FORMS {g} {side}') if l.startswith('F ')]
    def _do(s,g,cmd,what,fail=True):
        O=set(s.goals())-{g}; r=s.raw(cmd)
        ok=any(l.strip() in('APPLIED','OK') or l.startswith('HIDDEN') or re.match(r'(APPALL|REWALL) [1-9]',l) or l.startswith('STEPS done') for l in r)
        N=[x for x in s.goals() if x not in O]
        if s.v: print(what[:150],'->',N if ok else ('FAILED',[l[:200] for l in r if not l.startswith(('GOAL','OPEN'))][-4:]),flush=True)
        if not ok and fail: raise Exception('step failed: '+what[:200])
        s.ok=ok
        return N
    def rule(s,g,x,fail=True): return s._do(g,f'SEL {g}\n{x}\nGO',x,fail)
    def hide(s,g,side,rx): return s._do(g,f'HIDE {g} {side} {rx}',f'hide {side} {rx}')[0]
    def keep(s,g,L=None,R=None):
        v=s.v; s.v=False
        if L is not None: g=s.hide(g,'L',f'^(?!.*({L}))')
        if R is not None: g=s.hide(g,'R',f'^(?!.*({R}))')
        s.v=v; return g
    def app(s,g,t,frx,srx,side='R',fail=True): return s._do(g,f'APPAT {g} {t} {side} {frx} ||| {srx}',f'app {t} {srx}',fail)
    def appall(s,g,t,srx,n=50,fail=True): return s._do(g,f'APPALL {g} {t} ||| {srx} ||| {n}',f'appall {t} {srx}',fail)
    def inst(s,g,t,side,frx,ins={},fail=True):
        return s._do(g,f'INST {g} {t} {side} {frx}'+(' ||| '+' ;; '.join(f'{a}={b}' for a,b in ins.items()) if ins else ''),f'inst {t} {frx[:60]} {ins}',fail)
    def dep(s,g,side,frx,srx,nth=0,fail=True):
        O=set(s.goals())-{g}; r=s.raw(f'DEP {g} {side} {frx} ||| {srx} ||| {nth}')
        print('dep',srx[:80],[l[:400] for l in r if l.startswith(('DEP','DBG','APPL','NOT','ERR'))][:6]); s.ok='APPLIED' in [l.strip() for l in r]
        if fail and not s.ok: raise Exception('dep')
        return [x for x in s.goals() if x not in O]
    def rw(s,g,rx,fail=True): return s._do(g,f'RWEQ {g} ||| {rx}',f'rweq {rx}',fail)[0]
    def cut(s,g,f):
        """returns (use, show)"""
        O=set(s.goals())-{g}; r=s.raw(f'SEL {g}\ncut "{f}";\nGO')
        N=[x for x in s.goals() if x not in O]
        if len(N)!=2: raise Exception('cut '+f[:200]+str([l[:300] for l in r if 'ERR' in l or 'CAUSE' in l][:4]))
        a,b=N; la=len(s.F(a,'L')); lb=len(s.F(b,'L'))
        r=(a,b) if la>lb else (b,a)
        if s.v: print('cut',f[:150],'use,show=',r,flush=True)
        return r
    def auto(s,g,n=5000,prune=False,script=False):
        O=set(s.goals())-{g}; t=time.time()
        if script: s.raw(f'SEL {g}\nauto steps={n};\nGO')
        else: r=s.raw(f'STEPS {g} {n}')
        N=[x for x in s.goals() if x not in O]
        if s.v: print(f'auto {g} {n} -> {N if len(N)<9 else len(N)} {time.time()-t:.1f}s',flush=True)
        if N and prune: s.raw(f'PRUNE {g}'); return [g]
        return N
    def prune(s,n):
        s.raw(f'PRUNE {n}'); assert n in s.goals(), f'prune {n} failed'
    def save(s,f): s.raw(f'SAVE {f}')
    def pp(s,g,L='.',R='.',w=400):
        a=s.F(g,'L'); b=[f for f in s.F(g,'R') if not re.search(r'^[\w.]+ = (values|result_createArray|null)$',f)]
        print(f'--- goal {g} L={len(a)} R={len(b)}')
        for f in a:
            if re.search(L,f): print('  L:',f[:w])
        for f in b:
            if re.search(R,f): print('  R:',f[:w])
        sys.stdout.flush()
