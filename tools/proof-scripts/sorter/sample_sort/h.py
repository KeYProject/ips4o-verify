import sys; sys.path.insert(0,'/home/tmp/claude-5720/s/220923667373/scratchpad/w6-samplesort-tmp/py')
from k import P
import re
AR=r'^(begin >= 0|end >= 129 .*|end <= 2147483647|\(2147483647 \+ end\) / .*|quotient_2 >= 0|(begin|end) [<>]= -?\d+ \+ quotient_2 .*|bucket_0 >= 0|result_partition.num_buckets (<=|>=) \d+)$'
def eqrw(p,g,lhs,rhs,keep=AR,n=3000):
    """cut lhs = rhs, prove arithmetically, rewrite everywhere"""
    v=p.v; p.v=False
    try:
        u,s=p.cut(g,f'{lhs} = {rhs}')
        s=p.keep(s,L=keep,R=r'^\(*'+re.escape(re.split(r'[ (]',lhs.lstrip('( '))[0])+'.* = ')
        N=p.auto(s,n)
        if N:
            for x in N[:3]: p.pp(x)
            raise Exception('eqrw open '+lhs)
        rx=re.escape(lhs).replace(r'\ ',' ?').replace(r'\(',r'\( ?')
        u=p.rw(u,'^'+rx+' = '+re.escape(rhs)+'$')
        print('eqrw',lhs)
    finally: p.v=v
    return u
def split(p,g):
    v=p.v; p.v=False; out=[]; todo=[g]
    while todo:
        x=todo.pop(0)
        r=p.inst(x,'andRight','R','.*',{},fail=False) if any(True for _ in [0]) else None
        if p.ok and r!=[x]: todo=r+todo
        else: out.append(x)
    p.v=v; return out
Q2a='-1 + quotient_2 * -4294967296 + end'; Q2b='-1 + end + quotient_2 * -4294967296'; Q2c='-2147483648 + (2147483647 + end) % 4294967296'
def tryrw(p,g,lhs,rhs):
    b=p.goals()
    txt=' '.join(p.F(g,'L')+p.F(g,'R'))
    if re.sub(r'\s','',lhs) not in re.sub(r'\s','',txt): return g
    try: return eqrw(p,g,lhs,rhs)
    except Exception as e:
        print('tryrw skip',lhs,str(e)[:300]); p.prune(g); return g
def start(p,g):
    g,=p.rule(g,'macro "symbex";')
    g,=p.rule(g,'macro "simp-upd";')
    g=tryrw(p,g,'quotient_2','0')
    for l in ('-1 + 0 * -4294967296 + end','-1 + end + 0 * -4294967296',Q2c): g=tryrw(p,g,l,'-1 + end')
    return g
def tail(p,g):
    r=[f for f in p.F(g,'R') if not re.match(r'^[\w.$]+ = [\w.]+$',f)]
    return r[0] if r else ''
BASE=r'^(begin|end|values\.length|bucket_0|result_partition\.num_buckets) (>=|<=|=) |wellFormed\('
FRM=BASE+r'|\\cap storage\.allArrays = |^heap.* = heapAfter_\w+$|created'
def depcl(p,g,side,frx,srx,showL=FRM,showR=r'created|= null|disjoint|wellF|&',n=4000,nth=0,extra=None,step=None):
    """apply dep contract, prove its premise, return use goal"""
    x,=p.dep(g,side,frx,srx,nth)
    f=[f for f in p.F(x,'L') if re.search(r'->.*(<->| = )',f) and 'wellFormed' in f and re.search(r'disjoint<|\\cap|subset',f)][-1]
    N=p.inst(x,'impLeft','L','^'+re.escape(f)+'$')
    assert len(N)==2,N
    show=[y for y in N if len(p.F(y,'R'))>len(p.F(min(N,key=lambda z:len(p.F(z,'R'))),'R'))]
    s=show[0]; u=[y for y in N if y!=s][0]
    s=p.hide(s,'L',r' -> .*(anon|heapAfter)')
    s=p.keep(s,L=showL,R=showR)
    L=p.auto(s,n)
    if L:
        for y in L[:1]: p.pp(y,w=250)
        raise Exception('dep show open %s'%L)
    return u
INV='Class_invariant_axiom_for_de_wiesler_Storage'
def invopen(p,g,side='L',srx=r'storage\.\$inv'):
    x,=p.app(g,INV,r'inv$',srx,side); return x
def unfoldh(p,g,h):
    """replace the constant heapAfter_h by its defining anon term everywhere"""
    x,=p.inst(g,'eqSymm','L',r'^heap.* = heapAfter_%s$'%h)
    return p.rw(x,r'^heapAfter_%s = '%h)
SELA=['selectOfAnon','simplifySelectOfAnon']
def storcap(p,g):
    """goal: storage.* cap storage.allArrays = {}"""
    x=invopen(p,g); x,=p.rule(x,'macro "nosplit-prop";')
    x=p.keep(x,L=r'^storage\.allArrays = |created|wellF',R='cap|null')
    return p.auto(x,3000)
NB='final<int>(result_partition, de.wiesler.PartitionResult::#num_buckets)'
def nbfacts(p,g):
    """2 <= num_buckets <= 512, quotient_1 = 0, num_buckets even"""
    u,s=p.cut(g,f'{NB} >= 2 & {NB} <= 512')
    s=p.keep(s,L=r'^de.wiesler.Functions.isValidBucketStarts\(.*heapAfter_partition = TRUE|result_createArray.length = 513',R=r'num_buckets >= 2|createArray = null')
    s,=p.app(s,'Definition_axiom_for_isValidBucketStarts_in_de_wiesler_Functions','.*',r'de.wiesler.Functions.isValidBucketStarts\(.*',side='L')
    N=p.auto(s,300)
    if N: p.pp(N[0]); raise Exception('nb')
    g,=p.inst(u,'andLeft','L',r'^result_partition\.num_buckets >= 2 & ')
    if '= quotient_1' in ' '.join(p.F(g,'L')):
        u,s=p.cut(g,'quotient_1 = 0')
        N=p.auto(p.keep(s,L=r'^result_partition.num_buckets (<=|>=) ',R='quotient_1'),1000)
        if N: p.pp(N[0]); raise Exception('q1')
        g=p.rw(u,'^quotient_1 = 0$')
        g=p.hide(g,'L',r'^result_partition.num_buckets (<=|>=) .*4294967296|^quotient_1|= 0$.*quotient_1')
    m=re.search(r'num_buckets / 2 = (quotient_\d+)',' '.join(p.F(g,'L')))
    u,s=p.cut(g,f'jmod({NB}, 2) = 0')
    s=p.keep(s,L=r'num_buckets',R=r'jmod')
    s=p.hide(s,'L','de.wiesler.Sorter|Functions')
    N=p.auto(s,3000)
    if N: p.pp(N[0]); raise Exception('even')
    u=p.hide(u,'L',r'^(?!de.wies).*quotient_3|jdiv|/ 4294967296')
    if '-1 + 0 * -4294967296 + result_partition.num_buckets' in ' '.join(p.F(u,'L')):
        u,s=p.cut(u,f'-1 + 0 * -4294967296 + {NB} = -1 + {NB}')
        N=p.auto(p.keep(s,L='zzz',R='^-1'),200); assert not N
        u=p.rw(u,r'^-1 \+ 0 \* -4294967296 \+ result_partition.num_buckets = ')
    return u
def oom(*a): pass
def invdep(p,g,srx=r'storage\.\$inv.*'):
    u=depcl(p,g,'R','inv',srx,showL=FRM+r'|\$inv@heapAfter',showR=r'created|= null|disjoint|wellF|&')
    N=p.auto(p.keep(u,L='inv',R='inv'),50); return N
def rwall(p,g):
    nb='result_partition.num_buckets'
    for l,r in (('moduloInt(-1 + end)','-1 + end'),('moduloInt(1 + bucket_0)','1 + bucket_0'),(f'moduloInt(-1 + {nb})',f'-1 + {nb}'),
                ('moduloInt(-1 + quotient_5 * 2)','-1 + quotient_5 * 2'),('-2147483648 + (2147483647 + quotient_5 * 2) % 4294967296','-1 + quotient_5 * 2'),
                ('moduloInt(-2147483647 + (2147483647 + quotient_5 * 2) % 4294967296)','quotient_5 * 2'),
                (f'-2147483648 + (2147483647 + {nb}) % 4294967296',f'-1 + {nb}'),('subJint(end, begin)','begin * -1 + end')):
        txt=re.sub(r'\s','',' '.join(p.F(g,'L')+p.F(g,'R')))
        if re.sub(r'\s','',l) in txt:
            u,s=p.cut(g,f'{l.replace(nb,NB)} = {r.replace(nb,NB)}')
            s=p.keep(s,L=r'^(begin|end|bucket_0|quotient_5|result_partition.num_buckets) (>=|<=) ',R=re.escape(re.split(r'[ (]',l)[0]))
            N=p.auto(s,2000)
            if N: p.pp(N[0]); raise Exception('rwall '+l)
            g=p.rw(u,'^'+re.escape(l).replace(r'\ ',' ?').replace(r'\(',r'\( ?')+' = ')
    return g
