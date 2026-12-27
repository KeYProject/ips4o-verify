from lib2 import *
def appall(p, g, tn, sre, maxn=50):
    O={x for x,_ in p.goals()}-{g}
    r=p.r.raw('APPALL %d %s ||| %s ||| %d\n'%(g,tn,sre,maxn))
    print([l for l in r if l.startswith('APPALL')], tn[:60], flush=True)
    new=[x for x,_ in p.goals() if x not in O]
    return new[0] if new else g
P.appall=appall
from heads import *
CT='Contract_axiom_for_%s_in_de_wiesler_%s'; DF='Definition_axiom_for_%s_in_de_wiesler_%s'
def bpt(name,h,arg=r'bucket_0'):
    return r'bucket_pointers\.%s\(%s\)%s'%(name,arg,HP[h])
def ctr(p,x,name,h,arg='bucket_0',steps=3000):
    "contract axiom for bucket_pointers.name(arg)@h; premise by auto; returns x unchanged if n/a"
    try: return p.contract(x, CT%(name,'BucketPointers'), bpt(name,h,arg), steps=steps)
    except SystemExit as e: print('  ctr n/a',name,h,str(e)[:60]); return x
def dfn(p,x,name,h,arg='bucket_0',side='L',maxn=3):
    for k in range(maxn):
        y=p.app(x, DF%(name,'BucketPointers'), bpt(name,h,arg), side=side, fail=False)
        if y==x: break
        x=y
    return x
def sh(p,x,pat='.',side='LR'):
    for s in side:
        for f in forms(p,x,s):
            f=nice(f)
            if re.search(pat,f): print('  ',s,f[:500])
def rng(p,x,term,keep,steps=2500,cond=None):
    "cut inRangeInt(term), prove by arithmetic from antecedent formulas matching keep; returns use goal"
    f=cond or 'inRangeInt(%s)'%term
    s,u=cut2(p,x,f)
    r=p.arith(s, keep, keepR='^'+re.escape(forms(p,s,'R')[0])[:60] if False else None, steps=steps)
    if r is not True: raise SystemExit('rng open %s'%f)
    return u
P.rng=rng
def cutar(p,x,f,keep,steps=3000,debug=False):
    "cut f; show branch: hide everything in antec not matching keep (nice names) and rest of succ; STEPS; returns use"
    s,u=cut2(p,x,f)
    O={y for y,_ in p.goals()}-{s}; y=s
    f0=forms(p,s,'R')[0]
    p.r.raw('HIDE %d R ^(?!%s$)\n'%(y,re.escape(f0))); y=[z for z in p.newgoals(O) if z!=u][0]
    p.r.raw('HIDE %d L ^(?!%s)\n'%(y,keep)); y=[z for z in p.newgoals(O) if z!=u][0]
    p.r.raw('STEPS %d %d\n'%(y,steps))
    left=p.newgoals(O)
    if left and left!=[u]:
        left=[l for l in left if l!=u]
        if left:
            print('CUTAR open',f,len(left)); 
            if debug: sh(p,left[0])
            p.r.raw('PRUNE %d\n'%x); return None
    return u
