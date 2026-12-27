exec(open('t1.py').read())
import time
def s3585(p,x):
    x=idx(p,x); x=dep1(p,x,bpt('lastReadOf','HC')); return p.tryauto(x,1000)
def s3586(p,x):
    x=idx(p,x); x=dep1(p,x,bpt('nextWriteOf','HC')); x=dep1(p,x,bpt('nextWriteOf','HD'),side='LR'[0]) if not p.tryauto(x,1000) else True
    return x is True or p.tryauto(x,1000)
BA='Definition_axiom_for_isBlockAligned%s_in_de_wiesler_Buffers'
DM='^(?!.*(bucket_starts|toReadCountOfBucket.*heapAfter_decrement_read))'
AL='|de.wiesler.Buffers|\\( 0 <= de.wiesler|bucket_pointers.(last|next)|wellF|bucket_pointers.num'
def s3595(p,x):
    p.r.raw('PRUNE %d'%x)
    x=idx(p,x); x=dep1(p,x,bpt('toReadCountOfBucket','HC'))
    TD='bucket_pointers.toReadCountOfBucket(bucket_0)@heapAfter_decrement_read'
    s,u=cut2(p,x,'inRangeInt(%s)'%TD); O={y for y,_ in p.goals()}-{s}
    p.r.raw('HIDE %d L .'%s); s=p.newgoals(O)[0]
    s=dfn(p,s,'toReadCountOfBucket','HD',side='R'); 
    if not p.tryauto(s,500): sh(p,s); raise SystemExit('inr')
    s,u=cut2(p,u,'inRangeInt(256 + %s)'%TD)
    if not leafk(p,s,'inRange|moduloInt'): raise SystemExit('inr2')
    u=p.appall(u,'moduloIntFixpoint',r'moduloInt\(.*',60); return leafk(p,u,'inRange|bucket_pointers.toRead|256') or u
def s3614(p,x):
    x=base(p,x); x=demod(p,x,only=DM); x=ctk(p,x,'Contract_axiom_for_isBlockAlignedAdd_in_de_wiesler_Buffers',r'de\.wiesler\.Buffers\.isBlockAlignedAdd.*',KT+AL,side='R'); return p.tryauto(x,3000) or x
def elt(p,x,h='H1',v='bucket_0'):
    x=p.allinst(x,r'^\\forall int b;.*elementsToReadOfBucketBlockClassified.*LOOP_1',v)
    return dfn(p,x,'elementsToReadOfBucketBlockClassified',h,arg=r'classifier, values, begin, end, '+v)
CB=r'-> classifier\.isClassifiedBlocksRange\(values'
def blocksH1(p,x):
    "from inv: classifier.isClassifiedBlocksRange(values, begin + nw, begin + (256 + r))@H1 = TRUE (closed form)"
    x=elt(p,x)
    x=eqs(p,x,CB,bpt('nextWriteOf','H1')); x=eqs(p,x,CB,bpt('lastReadOf','H1'))
    for k in range(3): x=p.app(x,'expand_addJint',r'addJint\((?!.*anon).*',side='L',freg=CB,fail=False)
    for k in range(5): x=p.app(x,'moduloIntFixpoint',r'moduloInt\((?!.*anon).*',side='L',freg=CB,fail=False)
    return x
def s3630(p,x):
    x=base(p,x); x=idx(p,x); x=blocksH1(p,x)
    sh(p,x,'isClassifiedBlocksRange')
    x=demod(p,x,only=DM)
    F='classifier.isClassifiedBlocksRange(values, begin + %s, begin + (256 + %s))@heapAfter_copy_nonoverlapping = TRUE'%(NWC,R0)
    s,u=cut2(p,x,F)
    s=upto(p,s,40); print(s)
    s=dep1(p,s,r'classifier\.isClassifiedBlocksRange.*heapAfter_copy_nonoverlapping',steps=6000)
    if not leafk(p,s,'classifier|bucket_pointers.next|inRangeInt|\\(|bucket_0|result_num',4000) and not p.tryauto(s,4000): return s
    return p.tryauto(u,3000) or u
def s3607(p,x):
    x=base(p,x); x=p.app(x,BA%'Sub',r'de\.wiesler\.Buffers\.isBlockAlignedSub.*',side='L'); return p.tryauto(x,3000) or x
def s3602(p,x):
    x=base(p,x); x=p.app(x,'Contract_axiom_for_isBlockAlignedSub_in_de_wiesler_Buffers',r'de\.wiesler\.Buffers\.isBlockAlignedSub.*'); return p.tryauto(x,3000) or x
def s3621(p,x):
    x=base(p,x); x=p.app(x,BA%'Add',r'de\.wiesler\.Buffers\.isBlockAlignedAdd.*',side='L'); x=demod(p,x,only=DM);return p.tryauto(x,3000) or x
def s3594(p,x):
    x=base(p,x); x=p.appall(x,BA%'',r'de\.wiesler\.Buffers::isBlockAligned\(bucket_pointers.*',9); x=demod(p,x,only=DM);
    return leafk(p,x,KT+AL,8000) or x
def aligned(p,x):
    "expand isBlockAligned definitions"
    return x
def gen(p,x):
    x=base(p,x); x=demod(p,x,only=DM); return p.tryauto(x,4000) or x
def s3639(p,x):
    x=base(p,x); x=idx(p,x); x=demod(p,x,only=DM)
    x=ctk(p,x,CT%('isClassifiedBlocksRangeSplit','Classifier'),r'classifier\.isClassifiedBlocksRangeSplit.*',KT+AL,side='R'); return p.tryauto(x,2000) or x
CC='classifier|0 <=|swap_|values|arr_|result_|inRange|begin|end|\\\\forall int i|\\\\if|wellF|exc'
def pre(p,x):
    x=base(p,x); x=idx(p,x); return demod(p,x,only=DM)
E3='begin + result_decrement_read + 256'
CANON=[('-256 + (begin + (256 + result_decrement_read))','begin + result_decrement_read',r'-256 \+ \( ?begin \+ \( ?256 \+ result_decrement_read ?\) ?\)'),
 ('256 + (begin + result_decrement_read)',E3,r'256 \+ \( ?begin \+ result_decrement_read ?\)'),
 ('begin + (256 + result_decrement_read)',E3,r'begin \+ \( ?256 \+ result_decrement_read ?\)')]
def canon(p,x):
    for a,b,rx in CANON:
        s,u=cut2(p,x,'%s = %s'%(a,b))
        if not leafk(p,s,'NOTHING',100): raise SystemExit('canon')
        x=u; ne=r'^(?!inRangeInt|begin|end|256|-256)'
        x=eqs(p,x,ne,rx,maxn=30); x=eqs(p,x,ne,rx,side='R',maxn=10)
    return x
def s3649(p,x):
    x=pre(p,x)
    x=p.app(x,DF%('isClassifiedBlocksRangeSplit','Classifier'),r'classifier\.isClassifiedBlocksRangeSplit.*',side='L')
    F='classifier.isClassifiedBlocksRange(values, begin + result_decrement_read, 256 + (begin + result_decrement_read))@heapAfter_copy_nonoverlapping = TRUE'
    s,u=cut2(p,x,F)
    if not leafk(p,s,'classifier.isClassifiedBlocksRange|\\\\if',500): sh(p,s,'isClassifiedBlocksR'); raise SystemExit('sp')
    x=p.app(u,DF%('isClassifiedBlocksRange','Classifier'),r'classifier\.isClassifiedBlocksRange\(values, begin \+ result_decrement_read,.*',side='L')
    x=upto(p,x,10)
    x=p.allinst(x,r'^\\forall int block','0')
    return leafk(p,x,'classifier.isClassifiedBlock|0|inRange|begin|end|val',5000) or x
def s4206(p,x):
    x=pre(p,x)
    def prem(p,s):
        for l in p.andsplit(s):
            if p.tryauto(l,2000): continue
            l=p.app(l,DF%('classOf','Classifier'),r'classifier\.classOf\(.*',side='R',fail=False)
            l=p.allinst(l,r'^\\forall int i;.*swap_1','0')
            if not leafk(p,l,CC,4000):
                l=upto(p,l,150); print(l)
                for y in (l if isinstance(l,list) else [l]): print('---'); sh(p,y,'(classify|swap_1)','LR')
                return False
        return True
    x=p.contract(x,CT%('classOfClassifiedBlockFromFirst','Classifier'),r'classifier\.classOfClassifiedBlockFromFirst.*',side='R',prem=prem); return p.tryauto(x,2000) or x
def s4216(p,x):
    x=pre(p,x); x=p.app(x,DF%('classOfClassifiedBlockFromFirst','Classifier'),r'classifier\.classOfClassifiedBlockFromFirst.*',side='L'); return p.tryauto(x,2000) or x
def s4217(p,x):
    x=pre(p,x); x=p.app(x,DF%('classOfClassifiedBlockFromFirst','Classifier'),r'classifier\.classOfClassifiedBlockFromFirst.*',side='L')
    def prem(p,s):
        for l in p.andsplit(s):
            if p.tryauto(l,2000): continue
            t=tail(p,l)
            if not t.startswith('\\forall'):
                l=fix(p,l)
                if leafk(p,l,KT,1000) or leafk(p,l,'classifier.isClassOf',1000): continue
            if not t.startswith('\\forall'): print('prem',nice(t)); return False
            l=sk1(p,l); i=NEWSK[0]; l=p.allinst(l,r'^\\forall int i;.*swap_1',i)
            l=stepK(p,l,'inRangeInt(%s)'%i,'inInt|0 <= '+i+'|'+i); l=stepK(p,l,'inRangeInt(0 + %s)'%i,'0 <= '+i+'|'+i); l=stepK(p,l,'inRangeInt(begin + %s + %s)'%(R0,i),KT+'|0 <= '+i+'|'+i); l=impL(p,l,r'^inRangeInt\(%s\) .*-> values'%i,'inRange|0 <=|'+i)
            l=fix(p,l); l=p.app(l,'moduloIntFixpoint','moduloInt.*',side='L',freg='^values.*swap_1',fail=False)
            if not leafk(p,l,CC+'|'+i,4000): sh(p,l,'swap_1'); return False
        return True
    x=p.contract(x,CT%('isClassOfSliceCopy','Classifier'),r'classifier\.isClassOfSliceCopy.*',side='R',prem=prem); return p.tryauto(x,2000) or x
def s4228(p,x):
    x=pre(p,x); x=ctk(p,x,CT%('countClassOfSliceEqLemma','Classifier'),r'classifier\.countClassOfSliceEqLemma.*',CC,side='R'); return p.tryauto(x,2000) or x
def s42595(p,x):
    p.r.raw('PRUNE %d'%x); x=p.app(x,DF%('isClassOfSliceCopy','Classifier'),r'classifier\.isClassOfSliceCopy.*',side='L'); x=fix(p,x); return p.tryauto(x,2000) or x
SOL={3649:s3649,4206:s4206,4216:s4216,4217:s4217,4228:s4228,42595:s42595,3639:s3639,3615:None,3595:s3595,3614:s3614,3630:s3630,3607:s3607,3602:s3602,3621:s3621,3594:s3594,3585:s3585,3586:s3586}
def run(L,f=None):
  for g in L:
    t=time.time(); print('=====',g)
    try:
        p.r.raw('PRUNE %d'%g); r=(f or SOL.get(g,gen))(p,g); print('RESULT',g,r,round(time.time()-t,1))
        if r is not True and r: print(nice(tail(p,r))[:300])
    except SystemExit as e: print('EXIT',g,nice(str(e))[:600])
