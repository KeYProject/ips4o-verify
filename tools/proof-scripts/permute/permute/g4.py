H1R=r'heap ?\[anon(?!.*HeapFunction>>\)\] ?\[anon.*HeapFunction>>\)\] ?\[anon).*LOOP_1<<anonHeapFunction>>\)\]'
def nameH(p,x,rx=H1R,side='L',freg='lastReadOf\\(bucket_0\\)'):
    "pull out heap term H1 as constant; replace everywhere; returns goal,name"
    O={y for y,_ in p.goals()}-{x}; before=set(forms(p,x,'L'))
    if not p.appat('pullOut',side,freg,rx,g=x,fail=False): raise SystemExit('nameH')
    x=p.newgoals(O)[0]
    eq=[f for f in forms(p,x,'L') if f not in before and re.search(r'\] = \w+$',f)][0]; nm=re.search(r' = (\w+)$',eq).group(1)
    print('HEAPNAME',nm)
    x=eqs(p,x,r'^(?!heap ?\[anon.*\] = %s$)'%nm,rx,maxn=80); x=eqs(p,x,'.',rx,side='R',maxn=40)
    HP['H1']=r' ?@'+nm
    return x,nm
def pre2(p,x):
    x=pre(p,x); x=canon(p,x); x,h=nameH(p,x)
    s,u=cut2(p,x,'wellFormed(%s)'%h)
    s=p.app(s,'applyEqReverse',h,side='R',freg=r'^wellFormed\(%s\)'%h)
    if not leafk(p,s,'wellFormed',500): sh(p,s,'wellF'); raise SystemExit('wf')
    return u,h
def leaves_(p,x): return p.andsplit(x)
SPC=r'bucket_pointers\.elementsToReadCountClassEqSplitBucket\(.*'
def splitinst(p,x,name,var,c):
    x=p.app(x,DF%(name,'BucketPointers'),r'bucket_pointers\.%s\(.*'%name,side='L')
    x=upto(p,x,5); 
    x=p.allinst(x,r'^\\forall int %s\w*;.*bsum'%var,c)
    return x
def impL(p,x,regex,keep=None,steps=3000):
    O={y for y,_ in p.goals()}-{x}
    out=p.r.raw('INST %d impLeft L %s\n'%(x,regex)); new=p.newgoals(O)
    if len(new)!=2: raise SystemExit('impL %s %s'%(regex[:60],new))
    s=max(new,key=lambda z:len(p.succ(z))); u=[z for z in new if z!=s][0]
    if keep and leafk(p,s,keep,steps): return u
    if p.tryauto(s,steps): return u
    print(nice(forms(p,s,'R')[0])[:800]); raise SystemExit('impL premise')
def expA(p,x,freg,side='L',n=4):
    "expand J ops + fixpoint inside formulas matching freg"
    for k in range(n): x=p.app(x,'expand_addJint',r'addJint\(.*',side=side,freg=freg,fail=False)
    for k in range(n): x=p.app(x,'moduloIntFixpoint',r'moduloInt\((?!.*bsum).*',side=side,freg=freg,fail=False)
    return x
def s4237_1(p,x):
    x,h=pre2(p,x); x=sk1(p,x); c=NEWSK[0]; x=idx(p,x,c)
    L=p.andsplit(x); b=[z for z in L if tail(p,z).startswith('bucket_pointers.writ')][0]; a=[z for z in L if z!=b][0]
    b=dep1(p,b,bpt('writtenCountOfBucket','HC',c)); print('RES b',p.tryauto(b,1000))
    x=splitinst(p,a,'elementsToReadCountClassEqSplitBucket','bucket',c)
    x=impL(p,x,r'^0 <= %s .*-> bucket_pointers\.elementsToReadCountClassEq\('%c,'classifier.num|bucket_pointers.num|inRange|0 <=|'+c)
    EQ=r'^bucket_pointers\.elementsToReadCountClassEq\(classifier, values, begin, end, %s\) @%s = '%(c,h)
    x=eqs(p,x,EQ,bpt('lastReadOf','H1')); x=expA(p,x,EQ)
    x=eqs(p,x,EQ,CANON[2][2])
    sh(p,x,EQ)
    # lemma at HC
    x=p.app(x,DF%('countClassOfSliceEqLemma','Classifier'),r'classifier\.countClassOfSliceEqLemma\(.*',side='L'); x=upto(p,x,5)
    x=p.allinst(x,r'^\\forall int \w+;.*classifier\.countClassOfSliceEq\(',c); 
    x=impL(p,x,r'^0 <= %s .*-> classifier\.countClassOfSliceEq\('%c,'classifier.num|bucket_pointers.num|inRange|0 <=|'+c)
    x=dep1(p,x,r'classifier\.countClassOfSliceEq\(.*heapAfter_copy_nonoverlapping',side='L',freg=r'^classifier\.countClassOfSliceEq\(')
    return x,h,c,EQ
def s4237_2(p,x,h,c,EQ):
    CN=r'classifier\.countClassOfSliceEq\(values, begin \+ result_decrement_read, begin \+ result_decrement_read \+ 256, %s\) ?@'%c
    # goal: E(HC,c) -> def ; E(h,c) -> eq
    x=eqs(p,x,'^moduloInt',r'bucket_pointers\.elementsToReadCountClassEq\(.*@'+h,side='R')
    x=p.app(x,DF%('elementsToReadCountClassEq','BucketPointers'),r'bucket_pointers\.elementsToReadCountClassEq\(.*heapAfter_copy_nonoverlapping',side='R',freg='^moduloInt')
    return x
def pull1(p,x,rx,side,freg):
    b4=set(forms(p,x,'L')); O={y for y,_ in p.goals()}-{x}
    if not p.appat('pullOut',side,freg,rx,g=x,fail=False): raise SystemExit('pull1 '+rx[:50])
    x=p.newgoals(O)[0]; eq=[f for f in forms(p,x,'L') if f not in b4 and re.search(r' = \w+$',f)][0]
    return x,re.search(r' = (\w+)$',eq).group(1)
def bsumeq(p,x,freg,body):
    "goal formula matching freg contains two bsums; prove them equal; body(p,goal,sk,case) solves both cases; returns use goal"
    BS=r'bsum\{int.*'
    x,n1=pull1(p,x,BS,'R',freg); x,n2=pull1(p,x,BS,'R',freg); print('BSUM',n1,n2)
    s,u=cut2(p,x,'%s = %s'%(n1,n2))
    r=n1,n2
    y=p.app(s,'equal_bsum3',r'%s = %s'%(n1,n2),side='R',freg='^%s = %s$'%(n1,n2),fail=False)
    if y==s: raise SystemExit('equal_bsum3')
    y=sk1(p,y); b=NEWSK[0]
    y=idx(p,y,b)
    O={z for z,_ in p.goals()}-{y}
    if not p.appat('ifthenelse_split','R',r'\\if \( ?%s = bucket_0'%b,r'\\if \( ?%s = bucket_0.*'%b,g=y,fail=False): raise SystemExit('ifsplit '+nice(forms(p,y,'R')[0]))
    L=p.newgoals(O); bad=[]
    for l in L:
        case='%s = bucket_0'%b in forms(p,l,'L')
        r=body(p,l,b,case); print('  CASE',case,r)
        if r is not True: bad.append((case,r))
    return u,bad
def body37(c):
    def f(p,l,b,case):
        if not case:
            l=dep1(p,l,r'bucket_pointers\.elementsToReadOfBucketCountClassEq\(.*heapAfter_copy_nonoverlapping'); return p.tryauto(l,1000) or l
        l=eqs(p,l,'elementsToReadOfBucketCountClassEq',b,side='R')
        l=p.app(l,DF%('elementsToReadOfBucketCountClassEq','BucketPointers'),r'bucket_pointers\.elementsToReadOfBucketCountClassEq\(.*',side='R')
        for _ in range(2):
            l=eqs(p,l,'countClassOfSliceEq',bpt('lastReadOf','HC'),side='R'); l=nwsame(p,l,'countClassOfSliceEq'); l=expA(p,l,'countClassOfSliceEq',side='R')
        print(nice(forms(p,l,'R')[0]))
        l=dep1(p,l,r'classifier\.countClassOfSliceEq\(.*heapAfter_copy_nonoverlapping'); return p.tryauto(l,1000) or l
    return f

def nwsame(p,l,freg):
    "rewrite nextWriteOf(bucket_0) at h and HC to the same term on the right side; add range fact"
    y=eqs(p,l,freg,bpt('nextWriteOf','H1'),side='R')
    if y==l: y=eqs(p,l,freg,bpt('nextWriteOf','HC'),side='R')
    for a in set(z.strip() for z in _args_of(forms(p,y,'R')[0],'moduloInt')):
        if 'nextWriteOf' in a and 'inRangeInt(%s)'%a not in forms(p,y,'L'): y=stepK(p,y,'inRangeInt(%s)'%a,KC+'|0 <=')
    return y
def s4237(p,x):
    x,h,c,EQ=s4237_1(p,x); x=s4237_2(p,x,h,c,EQ)
    u,bad=bsumeq(p,x,'^moduloInt',body37(c))
    if bad: return bad[0][1]
    if leafk(p,u,'classifier.countClass|begin|bsum|bucket_pointers.num|0 <=|moduloInt|inRange|.*b_0',3000): return True
    sh(p,u,'(classifier.countClass|bsum)'); return u
def s4250(p,x):
    p.r.raw('PRUNE %d'%x); x=sk1(p,x); c=NEWSK[0]
    x=p.allinst(x,r'^\\forall int b;.*heapAfter_copy_nonoverlapping',c); x=p.allinst(x,r'^\\forall int b;.*elementsToReadOfBucketBlockClassified.*LOOP_1',c)
    KK='classifier.num|bucket_pointers.num|inRange|inInt|result_num|0 <=|'+c
    x=impL(p,x,r'^inRangeInt.*-> bucket_pointers\.writtenCountOfBucket',KK); x=impL(p,x,r'^inRangeInt.*-> bucket_pointers\.elementsToReadOfBucketBlock',KK)
    return x
SOL.update({4237:s4237,4250:s4250})
BSN='de.wiesler.BucketPointers::bucketStart(bucket_pointers, result_num_buckets)'
def factB(p,x):
    F='begin + %s <= 2147483647'%BSN
    if F in forms(p,x,'L'): return x
    if 'inRangeInt(begin * -1 + end)' not in forms(p,x,'L'):
        x=stepK(p,x,'inRangeInt(begin * -1 + end)','begin|end|values.length')
    if any('blockAligned(moduloInt(' in f.replace(' ','') for f in forms(p,x,'L')):
        for k in range(6):
            y=p.app(x,'moduloIntFixpoint',r'moduloInt\( ?begin \* -1 \+ end\)',side='L',fail=False)
            if y==x: break
            x=y
    s,u=cut2(p,x,F)
    s=p.lemma(s,'de.wiesler.BucketPointers::blockAlignedInRange(begin * -1 + end)','BucketPointers')
    s=ctk(p,s,CT%('blockAligned','Buffers'),r'de\.wiesler\.Buffers::blockAligned.*','begin|end|values.length|inRange',side='L')
    if not leafk(p,s,r'begin|end|values.length|inRange|de\.wiesler|\(|\\if \(inInt',3000): sh(p,s,'blockAl'); raise SystemExit('factB')
    return u
def inrdef(p,x,term,name,sreg):
    "inRangeInt(term), by definition axiom + moduloIntIsInRangeInt"
    s,u=cut2(p,x,'inRangeInt(%s)'%term); O={y for y,_ in p.goals()}-{s}
    p.r.raw('HIDE %d L .'%s); s=p.newgoals(O)[0]
    s=p.app(s,DF%(name,'BucketPointers'),sreg,side='R'); s=p.app(s,'expand_addJint','addJint.*',side='R',fail=False)
    if not p.tryauto(s,300): sh(p,s); raise SystemExit('inrdef')
    return u
ECE='elementsToReadCountClassEq'
def s4250b(p,x):
    x=s4250(p,x); c=NEWSK[0]
    x=factB(p,x)
    T1='bucket_pointers.elementsToReadCountClassEq(classifier, values, begin, end, %s)@heapAfter_copy_nonoverlapping'%c
    arg='classifier, values, begin, end, '+c
    x=inrdef(p,x,T1,ECE,bpt(ECE,'HC',arg))
    KP='classifier|bucket_pointers|inRange|inInt|result_num|0 <=|begin|end|values|wellF|heap|(anon|HD)|'+c
    def pr(p,s):
        for l in p.andsplit(s):
            if not leafk(p,l,'(?!\\\\\\forall)',4000) and not p.tryauto(l,4000): print('pr open',nice(forms(p,l,'R')[0])); return False
        return True
    x=p.contract(x,CT%(ECE,'BucketPointers'),bpt(ECE,'HC',arg),side='L',prem=pr)
    x=p.contract(x,CT%(ECE,'BucketPointers'),bpt(ECE,'H1',arg),side='L',prem=pr)
    for s in 'RL':
        for k in range(3): x=p.app(x,DF%('countBucketElementsEverywhere','Permute'),r'de\.wiesler\.Permute\.countBucketElementsEverywhere\(values, begin, end, %s,.*'%c,side=s,fail=False)
    print(nice(tail(p,x)))
    s,u=cut2(p,x,'%s = result_classify'%c)
    L=[leafk(p,z,'(?!.*forall).*'+c,4000) for z in (s,u)]
    if all(L): return True
    print(L); x=s if not L[0] else u
    sh(p,x,c); return x
SOL.update({4250:s4250b})
def s4326(p,x):
    p.r.raw('PRUNE %d'%x)
    x=p.allinst(x,r'^\\forall int b;.*toReadCountOfBucket\(b\) ?@heapAfter_place_block <=','bucket_0')
    x=p.app(x,'precOfInt','.*',freg='^prec')
    x=ctr(p,x,'toReadCountOfBucket','HP')
    return p.tryauto(x,3000) or x
def s4330(p,x):
    p.r.raw('PRUNE %d'%x); x=sk1(p,x); c=NEWSK[0]
    for r in [r'^\\forall int element;.*heapAfter_place_block',r'^\\forall int element;(?!.*heapAfter_place_block).*countElement\(swap_1.*bucket_pointers\.elementsToReadCountElement\(values, begin, end, element\)\)$']: x=p.allinst(x,r,c)
    if leafk(p,x,'(?!.*forall).*'+c,3000): return True
    sh(p,x,c); return x
def s4332(p,x):
    p.r.raw('PRUNE %d'%x); x=sk1(p,x); c=NEWSK[0]
    for r in [r'^\\forall int b;.*heapAfter_place_block.*countBucketEl',r'^\\forall int b;(?!.*heapAfter_place_block).*heapAfter_copy.*countBucketEl',r'^\\forall int b;(?!.*heapAfter_place_block).*countBucketEl.*heapAfter_copy']:
        try: x=p.allinst(x,r,c)
        except SystemExit as e: print(e)
    if leafk(p,x,'(?!.*forall).*'+c+'|classifier.num|bucket_pointers.num',3000): return True
    sh(p,x,c); return x
def s4331(p,x):
    p.r.raw('PRUNE %d'%x); x=sk1(p,x); c=NEWSK[0]; x=idx(p,x,c); x=idx(p,x)
    x=p.allinst(x,r'^\\forall int b;.*toReadCountOfBucket\(b\) ?@heapAfter_place_block <=',c)
    x=impL(p,x,r'->.*heapAfter_place_block <= ','0 <=|result_num|classifier.num|bucket|inR|'+c)
    x=p.allinst(x,r'^\\forall int b;.*toReadCountOfBucket\(b\) ?@heap ?\[anon.*LOOP_1.* = 0',c)
    x=ctr(p,x,'toReadCountOfBucket','HP',c)
    x=dep1(p,x,bpt('toReadCountOfBucket','HC',c),side='L')
    if leafk(p,x,'(?!.*forall).*'+c+'|bucket_0|result_num|bucket_pointers.num',3000): return True
    sh(p,x,c); return x
SOL.update({4326:s4326,4330:s4330,4332:s4332,4331:s4331})

def base60(p,x,E):
    pass
SP={'E':('elementsToReadCountElementSplitBucket','element',r'^inRangeInt\(%s\).*-> bucket_pointers\.elementsToReadCountElement\(')}
def body60(c):
    def f(p,l,b,case):
        if not case:
            l=dep1(p,l,r'bucket_pointers\.elementsToReadOfBucketCountElement\(.*heapAfter_copy_nonoverlapping'); return p.tryauto(l,1000) or l
        l=eqs(p,l,'elementsToReadOfBucketCountElement',b,side='R')
        l=p.app(l,DF%('elementsToReadOfBucketCountElement','BucketPointers'),r'bucket_pointers\.elementsToReadOfBucketCountElement\(.*',side='R')
        for _ in range(2):
            l=eqs(p,l,'countElement',bpt('lastReadOf','HC'),side='R'); l=nwsame(p,l,'countElement'); l=expA(p,l,'countElement',side='R')
        l=dep1(p,l,r'de\.wiesler\.Functions\.countElement\(.*heapAfter_copy_nonoverlapping',name='countElement'); return p.tryauto(l,1000) or l
    return f
def bodyW(p,l,b,case):
    l=dep1(p,l,r'bucket_pointers\.writtenElementsOfBucketCountElement\(.*heapAfter_copy_nonoverlapping'); return p.tryauto(l,1000) or l
def bsumeq0(p,x,freg,body):
    BS=r'bsum\{int.*'
    x,n1=pull1(p,x,BS,'R',freg); x,n2=pull1(p,x,BS,'R',freg)
    s,u=cut2(p,x,'%s = %s'%(n1,n2))
    y=p.app(s,'equal_bsum3',r'%s = %s'%(n1,n2),side='R',freg='^%s = %s$'%(n1,n2))
    y=sk1(p,y); b=NEWSK[0]; y=idx(p,y,b); r=body(p,y,b,False); print(' W',r)
    return u,r
CNE=r'de\.wiesler\.Functions\.countElement\(values, begin \+ result_decrement_read, begin \+ result_decrement_read \+ 256, %s\) ?@'
def s4260(p,x):
    x,h=pre2(p,x); x=factB(p,x); x=idx(p,x); x=sk1(p,x); c=NEWSK[0]
    L=p.andsplit(x); b=[z for z in L if tail(p,z).startswith('bucket_pointers.writ')][0]; a=[z for z in L if z!=b][0]
    WE='writtenElementsCountElement'
    b=p.app(b,DF%(WE,'BucketPointers'),r'bucket_pointers\.%s\(.*'%WE,side='R'); b=p.app(b,DF%(WE,'BucketPointers'),r'bucket_pointers\.%s\(.*'%WE,side='R')
    u,r=bsumeq0(p,b,'bsum',bodyW)
    if r is not True: return r
    if not leafk(p,u,'bsum',500): raise SystemExit('W use')
    E='elementsToReadCountElement'
    x=splitinst(p,a,E+'SplitBucket','element',c)
    x=impL(p,x,r'^inRangeInt\(%s\).*-> bucket_pointers\.%s\(.*bsum'%(c,E),'inRange|inInt|'+c) if any(re.search(r'^inRangeInt\(%s\).*->.*bsum'%c,f) for f in forms(p,x,'L')) else x
    EQ=r'^bucket_pointers\.%s\(values, begin, end, %s\) ?@%s = '%(E,c,h)
    x=eqs(p,x,EQ,bpt('lastReadOf','H1')); x=expA(p,x,EQ); x=eqs(p,x,EQ,CANON[2][2])
    x=p.allinst(x,r'^\\forall int element;.*countElement\(values, begin \+ result_decr.*= de\.wiesler\.Functions\.countElement\(swap_1',c)
    x=impL(p,x,r'^inRangeInt\(%s\).*-> de\.wiesler\.Functions\.countElement\(values, begin \+'%c,'inRange|inInt|'+c)
    CF=r'^de\.wiesler\.Functions\.countElement\(values'
    for _ in range(3): x=p.app(x,'moduloIntFixpoint',r'moduloInt\(.*',side='L',freg=CF,fail=False)
    x=eqs(p,x,CF,CANON[1][2])
    x=dep1(p,x,(CNE%c)+'heapAfter_copy_nonoverlapping',side='L',freg=r'^de\.wiesler\.Functions\.countElement\(',name='countElement')
    x=eqs(p,x,'^moduloInt',r'bucket_pointers\.%s\(.*@%s'%(E,h),side='R')
    x=p.app(x,DF%(E,'BucketPointers'),r'bucket_pointers\.%s\(.*heapAfter_copy_nonoverlapping'%E,side='R',freg='^moduloInt')
    u,bad=bsumeq(p,x,'^moduloInt',body60(c))
    if bad: return bad[0][1]
    if leafk(p,u,'de.wiesler.Functions.countEl|begin|bsum|moduloInt|inRange|.*'+c,3000): return True
    sh(p,u,'(countElement|bsum)'); return u
def s4269(p,x):
    p.r.raw('PRUNE %d'%x); x=sk1(p,x); c=NEWSK[0]
    x=p.allinst(x,r'^\\forall int element;.*heapAfter_copy_nonoverlapping.*writtenElementsCountElement',c); x=p.allinst(x,r'^\\forall int element;.*bucket_pointers\.countElement\(.*LOOP_1',c)
    CE='countElement'
    for s in 'RL':
        for k in range(3): x=p.app(x,DF%(CE,'BucketPointers'),r'bucket_pointers\.countElement\(values, begin, end, overflow, %s\).*'%c,side=s,fail=False)
    if leafk(p,x,'(?!.*forall).*'+c,3000): return True
    sh(p,x,c); return x
def splitlem(name):
  def f(p,x):
    p.r.raw('PRUNE %d'%x)
    x=dfn(p,x,'toReadCountOfBucket','H1')
    x=ctr(p,x,'lastReadOf','H1'); x=ctr(p,x,'nextWriteOf','H1')
    x,h=nameH(p,x,side='R',freg='lastReadOf'); s,x=cut2(p,x,'wellFormed(%s)'%h); s=p.app(s,'applyEqReverse',h,side='R',freg=r'^wellFormed\(%s\)'%h)
    if not leafk(p,s,'wellFormed',500): raise SystemExit('wf')
    LR='bucket_pointers.lastReadOf(bucket_0)@'+h; NW='bucket_pointers.nextWriteOf(bucket_0)@'+h
    K=KC+r'|bucket_pointers|\\if'
    for F in ['inRangeInt(end + begin * -1)',NW+' >= 0',NW+' < '+LR,LR+' <= end + begin * -1','%s <= %s - 256'%(NW,LR)]: x=stepK(p,x,F,K,5000)
    K2=r'begin|end|values|inRange|bucket_pointers\.(last|next)\w+\(bucket_0\) ?@%s [<>]'%h
    for F in ['begin + '+LR,'begin + %s - 256'%LR,'begin + '+NW]: x=stepK(p,x,'inRangeInt(%s)'%F,K2)
    def prem(p,s):
        for l in p.andsplit(s):
            if p.tryauto(l,300): continue
            l=fix(p,l)
            if not leafk(p,l,K2,2500) and not p.tryauto(l,2500): print('pr',nice(forms(p,l,'R')[0])); return False
        return True
    x=p.contract(x,CT%(name,'BucketPointers'),r'bucket_pointers\.%s\(.*'%name,side='R',prem=prem)
    return p.tryauto(x,1500) or x
  return f
def s45575(p,x):
    p.r.raw('PRUNE %d'%x); x=ctr(p,x,'toReadCountOfBucket','H1')
    x,h=nameH(p,x,side='R',freg='^bucket_pointers.toRead')
    F='bucket_pointers.toReadCountOfBucket(bucket_0)@%s'%h
    s,x=cut2(p,x,F+' = 0')
    s=p.app(s,'Definition_axiom_for_isBlockAligned_in_de_wiesler_Buffers',r'de\.wiesler\.Buffers::isBlockAligned.*',side='L',freg='toReadCount')
    if not leafk(p,s,r'bucket_pointers\.toRead|\(|\\if',4000): sh(p,s,'toRead','LR'); raise SystemExit('45575')
    x=sk1(p,x); c=NEWSK[0]; x=p.allinst(x,r'^\\forall int b;.*toReadCountOfBucket\(b\) ?@%s = 0'%h,c)
    if leafk(p,x,'(?!.*forall).*(%s|bucket_0|result_num)'%c,3000): return True
    sh(p,x,c); return x
SOL.update({4260:s4260,4269:s4269,2903:splitlem('elementsToReadCountClassEqSplitBucket'),2904:splitlem('elementsToReadCountElementSplitBucket'),45575:s45575})

def s42596(p,x):
    x=pre(p,x); x=canon(p,x)
    x,h=nameH(p,x); s,x=cut2(p,x,'wellFormed(%s)'%h); s=p.app(s,'applyEqReverse',h,side='R',freg=r'^wellFormed\(%s\)'%h)
    if not leafk(p,s,'wellFormed',500): raise SystemExit('wf')
    x=factB(p,x); x=sk1(p,x); c=NEWSK[0]; x=idx(p,x,c)
    KK='classifier.num|bucket_pointers.num|inRange|inInt|result_num|0 <=|'+c
    x=p.allinst(x,r'^\\forall int b;.*countBucketElementsEverywhere.*heapAfter_copy_nonoverlapping',c); x=impL(p,x,r'^inRangeInt.*-> de\.wiesler\.Permute\.countBucket',KK)
    x=p.allinst(x,r'^\\forall int b;.*elementsToReadOfBucketBlockClassified.*@%s'%h,c); x=impL(p,x,r'^inRangeInt.*-> bucket_pointers\.elementsToReadOfBucketBlock.*@'+h,KK)
    x=p.allinst(x,r'^\\forall int b;.*bucketSize',c); x=impL(p,x,r'^inRangeInt.*-> bucket_pointers\.elementsToReadOfBucketBlock.*bucketSize',KK)
    for l in p.andsplit(x):
        t=nice(tail(p,l)); print('--',t[:150])
        if 'bucketSize' in t: 
            r=leafk(p,l,'(?!.*forall).*'+c,3000)
        elif 'writtenElementsOf' in t:
            l=dep1(p,l,r'bucket_pointers\.writtenElementsOfBucketClassified\(.*heapAfter_copy_nonoverlapping'); r=leafk(p,l,'(?!.*forall).*'+c,3000)
        else:
            u,s=cut2(p,l,c+' = bucket_0')
            z,u=cut2(p,u,'2 * %s + 1 < bucket_0 * 2 | bucket_0 * 2 < 2 * %s'%(c,c))
            if not leafk(p,z,'NOTHING',1000): raise SystemExit('parity')
            u=dep1(p,u,r'bucket_pointers\.elementsToReadOfBucketBlockClassified\(.*heapAfter_copy_nonoverlapping',side='R'); r=leafk(p,u,'(?!.*forall).*'+c,3000); print('   ne',r)
            O={y for y,_ in p.goals()}-{s}
            s=eqs(p,s,'elementsToReadOfBucketBlockClassified',c,side='R')
            s=p.app(s,DF%('elementsToReadOfBucketBlockClassified','BucketPointers'),r'bucket_pointers\.elementsToReadOfBucketBlockClassified\(.*',side='R')
            for _ in range(2):
                s=eqs(p,s,'isClassifiedBlocksRange',bpt('lastReadOf','HC'),side='R'); s=eqs(p,s,'isClassifiedBlocksRange',bpt('nextWriteOf','HC'),side='R') if False else s; s=expA(p,s,'isClassifiedBlocksRange',side='R')
            s=p.app(s,DF%('isClassifiedBlocksRangeSplit','Classifier'),r'classifier\.isClassifiedBlocksRangeSplit.*',side='L')
            print('  eq:',nice(tail(p,s))[:300])
            r2=leafk(p,s,r'classifier\.isClassifiedBlocksRange|\\if|inRange',3000)
            if not r2: sh(p,s,'isClassifiedBlocksRange')
            r=r and r2
        print('   ',r)
        if not r: bad=l
    return not any(z in dict(p.goals()) for z in [x]) 
SOL.update({42596:s42596})

K0=lambda c:'classifier.num|bucket_pointers.num|inRange|inInt|result_num|0 <=|'+c
def emptyrange(p,x,h,c,fn):
    "x: goal   Fn(values, .., ..) = 0  with toReadCount(c)@h = 0"
    pass
def zeroE(p,x,h,E,arg,defs):
    "cut E(arg)@h = 0 ; defs(p,l,b) solves etrb(b)@h = 0"
    F='bucket_pointers.%s(%s)@%s = 0'%(E,arg,h)
    s,u=cut2(p,x,F)
    s=p.app(s,DF%(E,'BucketPointers'),r'bucket_pointers\.%s\(.*'%E,side='R')
    y,n=pull1(p,s,r'bsum\{int.*','R','bsum'); s2,u2=cut2(p,y,n+' = 0')
    s2=eqs(p,s2,'^bsum',r'%s'%n,maxn=1) if False else p.app(s2,'applyEqReverse',n,side='R',freg='^%s = 0'%n)
    s2=p.app(s2,'bsum_zero_right',r'bsum.*',side='R',freg='^bsum',fail=False) if not forms(p,s2,'R')[0].startswith('\\forall') else s2
    s2=p.app(s2,'bsum_zero_right',r'.*',side='R',freg='^bsum',fail=False)
    s2=sk1(p,s2); b=NEWSK[0]
    r=defs(p,s2,b)
    r2=leafk(p,u2,n+'|moduloInt',500)
    print('zeroE',E,r,r2)
    return u,(r is True and r2)
def etrb0(h,name,inner):
    def f(p,l,b):
        l=p.allinst(l,r'^\\forall int b;.*toReadCountOfBucket\(b\) ?@%s = 0'%h,b)
        l=impL(p,l,r'^inRangeInt.*-> bucket_pointers\.toReadCountOfBucket',K0(b)+'|bucket_0|bucket_')
        l=idx(p,l,b)
        l=dfn(p,l,'toReadCountOfBucket','H1',b); l=ctr(p,l,'nextWriteOf','H1',b); l=ctr(p,l,'lastReadOf','H1',b)
        NW='bucket_pointers.nextWriteOf(%s)@%s'%(b,h); LR='bucket_pointers.lastReadOf(%s)@%s'%(b,h)
        K=r'begin|end|values.length|inRange|de\.wiesler|\(|\\if|bucket_pointers\.(next|last|num|toR)|result_num|0 <=|'+b
        for F in [LR+' <= '+NW,'inRangeInt(begin + %s)'%NW,'inRangeInt(begin + %s)'%LR]: l=stepK(p,l,F,K,5000)
        l=p.app(l,DF%(name,'BucketPointers'),r'bucket_pointers\.%s\(.*'%name,side='R'); l=expA(p,l,'values',side='R')
        l=p.app(l,DF%(inner[0],inner[1]),r'.*\.%s\(.*'%inner[0],side='R')
        l=p.app(l,'bsum_empty','bsum.*',side='R',fail=False) if False else l
        if leafk(p,l,'begin|inRange|bucket_pointers\\.(next|last)',3000): return True
        sh(p,l,'(bsum|%s)'%b,'LR'); return l
    return f
def nameH0(p,x):
    H0R=r'heap ?\[anon(?!.*LOOP_1).*LOOP_0<<anonHeapFunction>>\)\]'
    x,h=nameH(p,x,H0R,freg=r'^bucket_pointers\.\$inv ?@'); s,x=cut2(p,x,'wellFormed(%s)'%h); s=p.app(s,'applyEqReverse',h,side='R',freg=r'^wellFormed\(%s\)'%h)
    if not leafk(p,s,'wellFormed',500): raise SystemExit('wf')
    return x,h
def s75169(p,x):
    p.r.raw('PRUNE %d'%x); x,h=nameH0(p,x); x=factB(p,x); x=sk1(p,x); c=NEWSK[0]
    x=stepK(p,x,'bucket_0 = result_num_buckets','bucket_0|result_num') if False else x
    x,ok=zeroE(p,x,h,'elementsToReadCountClassEq','classifier, values, begin, end, '+c,etrb0(h,'elementsToReadOfBucketCountClassEq',('countClassOfSliceEq','Classifier')))
    if not ok: return x
    x=p.allinst(x,r'^\\forall int b;.*toReadCountOfBucket\(b\) ?@%s = 0'%h,c); x=p.allinst(x,r'^\\forall int b;.*countBucketElementsEverywhere.*@%s'%h,c)
    x=p.app(x,DF%('countBucketElementsEverywhere','Permute'),r'de\.wiesler\.Permute\.countBucketElementsEverywhere\(values, begin, end, %s,.*'%c,side='L')
    if leafk(p,x,'(?!.*forall).*(%s|bucket_0|num_b)'%c,4000): return True
    sh(p,x,c); return x
def s75170(p,x):
    p.r.raw('PRUNE %d'%x); x,h=nameH0(p,x); x=factB(p,x); x=sk1(p,x); c=NEWSK[0]
    x,ok=zeroE(p,x,h,'elementsToReadCountElement','values, begin, end, '+c,etrb0(h,'elementsToReadOfBucketCountElement',('countElement','Functions')))
    if not ok: return x
    WE='writtenElementsCountElement'
    x=inrdef(p,x,'bucket_pointers.%s(values, begin, end, overflow, %s)@%s'%(WE,c,h),WE,r'bucket_pointers\.%s\(.*'%WE)
    x=p.allinst(x,r'^\\forall int element;.*countElement\(.*@%s = '%h,c)
    x=p.app(x,DF%('countElement','BucketPointers'),r'bucket_pointers\.countElement\(.*%s.*'%c,side='L')
    if leafk(p,x,'(?!.*forall).*(%s)'%c,4000): return True
    sh(p,x,c); return x
SOL.update({75169:s75169,75170:s75170})

def s448(p,x):
    p.r.raw('PRUNE %d'%x); x=sk1(p,x); c=NEWSK[0]
    x=p.app(x,DF%('countElement','BucketPointers'),r'bucket_pointers\.countElement\(.*%s.*'%c,side='R')
    WE='writtenElementsCountElement'; F='bucket_pointers.%s(values, begin, end, overflow, %s)'%(WE,c)
    E='bucket_pointers.elementsToReadCountElement(values, begin, end, %s)'%c
    x=inrdef(p,x,E,'elementsToReadCountElement',r'bucket_pointers\.elementsToReadCountElement\(.*')
    s,u=cut2(p,x,F+' = 0')
    if not leafk(p,u,'bucket_pointers.%s|inRange'%WE,1000): sh(p,u,c); raise SystemExit('448 use')
    s=p.app(s,DF%(WE,'BucketPointers'),r'bucket_pointers\.%s\(.*'%WE,side='R',freg='^bucket_pointers.%s'%WE)
    y,n=pull1(p,s,r'bsum\{int.*','R','bsum'); s2,u2=cut2(p,y,n+' = 0')
    if not leafk(p,u2,n+'|moduloInt',500): raise SystemExit('448 u2')
    s2=p.app(s2,'applyEqReverse',n,side='R',freg='^%s = 0'%n)
    s2=p.app(s2,'bsum_zero_right',r'.*',side='R',freg='^bsum'); l=sk1(p,s2); b=NEWSK[0]
    l=writ0(p,l,b)
    W='writtenElementsOfBucketCountElement'
    l=p.app(l,DF%(W,'BucketPointers'),r'bucket_pointers\.%s\(.*'%W,side='R')
    l=eqs(p,l,W+'|countElement',r'bucket_pointers\.writtenCountOfBucket\(%s\)'%b,side='R'); l=eqs(p,l,'countElement',bpt('nextWriteOf','h',b),side='R')
    l=upto(p,l,8)
    for z in (l if isinstance(l,list) else [l]):
        z=expA(p,z,'countElement',side='R'); z=fold(p,z,'countElement','Functions','de.wiesler.Functions')
        if not leafk(p,z,KZ,4000): sh(p,z,'(count|bsum)','LR'); return z
    return True
def writ0(p,l,b):
    "in initial heap: nextWriteOf(b) = bucketStart(b)"
    HP['H1x']=''
    l=factB(p,l); l=idx(p,l,b)
    l=p.allinst(l,r'^\\forall int b;.*writtenCountOfBucket\(b\) = 0',b); l=impL(p,l,r'^inRangeInt.*-> bucket_pointers\.elementsToReadOf',K0(b))
    s,l1=cut2(p,l,'bucket_pointers.writtenCountOfBucket(%s) = 0'%b)
    if not leafk(p,s,'.*writtenCountOfBucket\\(%s\\) = 0'%b,500): sh(p,s,b); raise SystemExit('w1')
    F='bucket_pointers.nextWriteOf(%s) = de.wiesler.BucketPointers::bucketStart(bucket_pointers, %s)'%(b,b)
    s,u=cut2(p,l1,F)
    s=dfn(p,s,'writtenCountOfBucket','h',b); s=ctr(p,s,'nextWriteOf','h',b)
    if not leafk(p,s,r'\(|subJint|moduloInt|bucket_pointers\.(next|num)|result_num|inR|subJ|begin',4000): sh(p,s,b); raise SystemExit('writ0')
    return u
def s450(p,x):
    p.r.raw('PRUNE %d'%x); x=sk1(p,x); c=NEWSK[0]; x=writ0(p,x,c)
    x=p.app(x,DF%('countBucketElementsEverywhere','Permute'),r'de\.wiesler\.Permute\.countBucketElementsEverywhere\(values, begin, end, %s,.*'%c,side='R')
    for l in p.andsplit(x):
        t=nice(tail(p,l)); print('--',t[:120])
        if 'writtenElementsOf' in t:
            W='writtenElementsOfBucketClassified'; l=p.app(l,DF%(W,'BucketPointers'),r'bucket_pointers\.%s\(.*'%W,side='R')
            l=eqs(p,l,'isClassOfSlice',r'bucket_pointers\.writtenCountOfBucket\(%s\)'%c,side='R'); l=eqs(p,l,'isClassOfSlice',bpt('nextWriteOf','h',c),side='R'); l=upto(p,l,8)
            for z in (l if isinstance(l,list) else [l]):
                z=expA(p,z,'isClassOf',side='R'); z=fold(p,z,'isClassOfSlice','Classifier','classifier')
                if not leafk(p,z,KZ,4000): sh(p,z,'isClassOf','LR'); return z
        elif not leafk(p,l,'(?!.*forall).*'+c,3000) : sh(p,l,c); return l
    return True
def smisc(p,x): return gen(p,x)
SOL.update({448:s448,450:s450,18236:gen,305821:gen,305822:gen})

KZ=r'begin|end|inRange|de\.wiesler\.BucketPointers|\( 0 <='
def fold(p,z,n,cl,pre):
    pre=pre.replace('.','\\.')
    for a in ['values','overflow']:
        for k in range(3):
            y=p.app(z,DF%(n,cl),r'%s\.%s\(%s.*'%(pre,n,a),side='R',fail=False)
            if y==z: break
            z=y
    return z
