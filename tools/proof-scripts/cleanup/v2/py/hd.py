from k import *
DEBUG=False
LOOP='Post (num_buckets)/U/Invariant Preserved an/if b_1 true/U/U/Post (write)/'
def label(p,g):
    r=p.r.raw('PATH %d\n'%g)[0]
    labs=[l.strip() for l in re.findall(r'\[\d+\] ([^/]*)', r)]
    labs=[l[:22] for l in labs if not l.startswith('CUT') and not l.startswith('Normal Execution')]
    return '/'.join(x.replace('Usage','U').replace('Validity','V') for x in labs)
def h_139(p,g):
    g=prep(p,g,[('def','bucketStartsOrdering','Functions'),('oss',),('np',)])
    return keepauto(p,g,nomod=True)
def h_145(p,g):
    g=prep(p,g,[('def','bucketStartsOrdering','Functions'),('oss',),('np',),('inst',r'bucketStart\(bucket_pointers, b\)','result_num_buckets'),('oss',)])
    return keepauto(p,g,keepL=SIMPLE[:-2]+r'|^\s*inRangeInt\(result_num_buckets\).*blockAligned.*$',nomod=True)
def h_149(p,g):
    g=prep(p,g,[('inst',r'bucketStart\(bucket_pointers, b\)','result_num_buckets'),('inst',r'bucketStart\(bucket_pointers, b\)','bucket_0'),('inst',r'bucketStart\(bucket_pointers, b\)','1 + bucket_0'),('oss',)])
    g=discharge(p,g,r'^inRangeInt\((result_num_buckets|bucket_0|1 \+ bucket_0)\)')
    g=conuse(p,g,'bucketStart','BucketPointers',r'.*bucketStart\(bucket_pointers, (bucket_0|addJint\(bucket_0, 1\)|1 \+ bucket_0|result_num_buckets)\)')
    g=conuse(p,g,'blockAligned','Buffers',r'.*blockAligned\(begin \* -1 \+ end\)')
    BA='de.wiesler.Buffers::blockAligned(begin * -1 + end)'
    K=r'blockAligned\(\s*begin|bucketStart\(bucket_pointers, (bucket_pointers.num_buckets|result_num_buckets)\)|^\s*begin |^\s*end |values.length|MAX_LEN|bucket_pointers.num_buckets = result_num_buckets'
    g=cutdemod(p,g,'subJint(%s, begin * -1 + end) = %s - (begin * -1 + end)'%(BA,BA), K)
    return keepauto(p,g,nomod=True)
H={'V':h_139, 'U/U/V':h_145, 'U/U/U/V':h_149}
def run(p, gs=None, only=None):
    res={}
    for g,_ in list(p.goals()):
        if gs and g not in gs: continue
        lab=label(p,g)
        if not lab.startswith(LOOP): continue
        k=lab[len(LOOP):]
        if k in H and (only is None or k in only):
            try:
                ok=H[k](p,g)
            except BaseException as e:
                print('HERR', k, e); ok=False
            if not ok: p.r.raw('PRUNE %d\n'%g)
            res[k]=ok; print('HANDLER', k, g, ok, flush=True)
    return res
def h_F1(p,g):
    g=prep(p,g,[('inst',r'bucketStart\(bucket_pointers, b\)','bucket_0'),('inst',r'bucketStart\(bucket_pointers, b\)','1 + bucket_0'),('oss',)])
    g=discharge(p,g,r'^inRangeInt\((bucket_0|1 \+ bucket_0)\)')
    O={x for x,_ in p.goals()}-{g}
    p.dep('L', r'nextWriteOf\(bucket_0\)\s*@heap\[anon', r'.*nextWriteOf\(bucket_0\).*@heap\[anon.*', g=g)
    g=nx2(p,O)[0]
    g=discharge(p,g,r'nextWriteOf',prx='disjoint',keepL=r'.',steps=3000)
    if g is None: return False
    return keepauto(p,g,nomod=True)
H['U/U/U/U/V']=h_F1
def h_F2(p,g):
    g=prep(p,g,[('def','bucketStartsOrdering','Functions'),('oss',),('np',)])
    g=conuse(p,g,'blockAligned','Buffers',r'.*blockAligned\(bucket_starts\[.*')
    if g is None: return False
    g=conuse(p,g,'nextWriteOf','BucketPointers',r'^\s*bucket_pointers.nextWriteOf\(bucket_0\)$')
    if g is None: return False
    for x in ['bucket_starts[bucket_0]','bucket_starts[1 + bucket_0]']:
        BA='de.wiesler.Buffers::blockAligned(%s)'%x
        K=r'blockAligned|bucketStart\(bucket_pointers, (1 \+ )?bucket_0\)|^\s*inRangeInt\(\s*begin \+|^\s*begin >= 0|^\s*bucket_starts\[(bucket_0|1 \+ bucket_0)\] >= |^\s*moduloInt\(1 \+ bucket_0\)'
        g=cutdemod(p,g,'subJint(%s, %s) = %s - %s'%(BA,x,BA,x), K)
        if g is None: return False
    return keepauto(p,g,nomod=True)
H['U/U/U/U/U/V']=h_F2
def h_F3(p,g):
    g=prep(p,g,[('def','bucketStartsOrdering','Functions'),('oss',),('np',),('def','writtenCountOfBucket','BucketPointers'),('oss',)])
    BS='de.wiesler.BucketPointers::bucketStart(bucket_pointers, bucket_0)'
    K=r'nextWriteOf\(bucket_0\) = result_write|result_write = bucket_pointers.nextWriteOf|bucketStart\(bucket_pointers, bucket_0\)|inRangeInt\(result_write\)|^\s*bucket_starts\[bucket_0\] >= 0'
    g=cutdemod(p,g,'subJint(bucket_pointers.nextWriteOf(bucket_0), %s) = result_write - %s'%(BS,BS), K)
    if g is None: return False
    return keepauto(p,g,nomod=True)
H['U/U/U/U/U/U/V']=h_F3
def h_F4(p,g):
    import f4t
    g0=g
    g=f4t.f4u(p,g0=g0,keep=True)
    if g is None: return False
    W='bucket_pointers.writtenCountOfBucket(bucket_0)'; L='buffers.bufferLen(bucket_0)'
    K=f4t.KM+r'|2147483647$'
    g=cutkeep(p,g,'inRangeInt(%s + %s)'%(W,L), K, dropL=r' -> |\\forall|@|bsum')
    if g is None: return False
    g=appall(p,g,'moduloIntFixpoint',r'^\s*moduloInt\( bucket_pointers.writtenCountOfBucket\(bucket_0\) \+ buffers.bufferLen\(bucket_0\)\)',3)
    return keepauto(p,g,nomod=True)
H['U/U/U/U/U/U/U/U/V']=h_F4
def h_wpin(p,g):
    K=r'result_write|bucketStart\(bucket_pointers, (1 \+ )?bucket_0\)|^\s*begin|^\s*bucket_starts\[bucket_0\] >= 0'
    g=cutkeep(p,g,'inRangeInt(begin + result_write)', K, dropL=r' -> |\\forall|@')
    if g is None: return False
    g=appall(p,g,'moduloIntFixpoint',r'^\s*moduloInt\(begin \+ result_write\)',3)
    return keepauto(p,g,nomod=True)
H['U/U/U/U/U/U/U/U/U/V']=h_wpin
def h_small_wc0(p,g):
    O={x for x,_ in p.goals()}-{g}
    p.appat('Contract_axiom_for_smallBufferSizeLemma_in_de_wiesler_Cleanup','L','smallBufferSizeLemma','.*smallBufferSizeLemma.*',g=g)
    g=nx(p,O)[0]
    g=discharge(p,g,'smallBufferSizeLemma')
    if g is None: return False
    return keepauto(p,g,nomod=True)
H['U/U/U/U/U/U/U/U/U/U/V/if b_2 true/U/V']=h_small_wc0
def h_small_cnt0(p,g):
    O={x for x,_ in p.goals()}-{g}
    p.st('rule allRight;',g); g=nx(p,O)[0]
    p.st('rule impRight;',g); g=nx(p,O)[0]
    g=prep(p,g,[('def','writtenElementsOfBucketCountElement','BucketPointers',r'.*writtenElementsOfBucketCountElement\(values, begin, end, overflow, bucket_0, element_\d+\)$'),('oss',)])
    BS='de.wiesler.BucketPointers::bucketStart(bucket_pointers, bucket_0)'
    g=cutkeep(p,g,'bucket_pointers.nextWriteOf(bucket_0) = %s'%BS, r'result_write', dropL=r' -> |\\forall|@')
    if g is None: return False
    g=conuse(p,g,'countElement','Functions',r'.*countElement\(values, .*')
    if g is None: return False
    KP='('+SIMPLE+r')|^\s*inRangeInt\(\s*begin \+.*$'
    KA=r'^\s*inRangeInt\(\s*begin \+ result_write\)|^\s*de.wiesler.BucketPointers::bucketStart\(bucket_pointers, bucket_0\) = result_write|^\s*bucket_pointers.nextWriteOf\(bucket_0\) = result_write'
    for t in ['de.wiesler.BucketPointers::bucketStart(bucket_pointers, bucket_0)','bucket_pointers.nextWriteOf(bucket_0)']:
        g=cutdemod(p,g,'addJint(begin, %s) = begin + result_write'%t, KA)
        if g is None: return False
    g=implkeep(p,g,r'^\s*0 <= addJint\(begin, de.wiesler.BucketPointers::bucketStart\(bucket_pointers, bucket_0\)\) & addJint\(begin, de.wiesler.BucketPointers::bucketStart\(bucket_pointers, bucket_0\)\) <= addJint\(begin, bucket_pointers.nextWriteOf.*',keepL=KP)
    if g is None: return False
    return keepauto(p,g,nomod=True)
H['U/U/U/U/U/U/U/U/U/U/V/if b_2 true/U/U/V']=h_small_cnt0
def h_small_post(p,g):
    g=prep(p,g,[('def','isClassOfSlice','Classifier',r'.*isClassOfSlice\(values, begin \+ bucket_starts\[\s*1 \+ bucket_0\], begin \+ bucket_starts\[\s*1 \+ bucket_0\], bucket_0\).*')])
    KP=r'^\s*bucket_starts\[1 \+ bucket_0\] >= bucket_starts\[bucket_0\]|^\s*wellFormed|writtenElementsOfBucketCountElement\(values, begin, end, overflow, bucket_0, element\) = 0|^\s*bucket_pointers.writtenCountOfBucket\(bucket_0\) = 0$|^\s*begin >= 0$|^\s*bucket_starts\[(1 \+ )?bucket_0\] >= 0$|^\s*inRangeInt\(begin \+ bucket_starts\[(1 \+ )?bucket_0\]\)$'
    return keepauto2(p,g,keepL=KP,rounds=[[('con','countElement','Functions',r'.*countElement\(values, begin \+ bucket_starts\[\s*1 \+ bucket_0\], begin \+ bucket_starts\[\s*1 \+ bucket_0\], element.*')]])
H['U/U/U/U/U/U/U/U/U/U/V/if b_2 true/U/U/U/U']=h_small_post
def h_pre_sort(p,g):
    KP=r'^\s*wellFormed|heapAfter_distribute|^\s*values.\$created = TRUE|^\s*values.length >= end|^\s*bucket_starts\[1 \+ bucket_0\] (<|>)=|inRangeInt\(\s*begin \+ bucket_starts|^\s*begin >= 0|^\s*bucket_starts\[bucket_0\] >= 0'
    return keepauto2(p,g,keepL=KP)
H['U/U/U/U/U/U/U/U/U/U/U/if b_2 false/U/U/Post (distribute)/U/U/U/U/U/V/U/if b_3 true/Pre (fallback_sort)']=h_pre_sort
def h_b3_align(p,g):
    g=conuse(p,g,'nextWriteOf','BucketPointers',r'^\s*bucket_pointers.nextWriteOf\(bucket_0\)$')
    if g is None: return False
    g=conuse(p,g,'bucketStart','BucketPointers',r'^\s*de.wiesler.BucketPointers::bucketStart\(bucket_pointers, 1 \+ bucket_0\)$')
    if g is None: return False
    g=prep(p,g,[('def','isBlockAligned','Buffers',r'.*isBlockAligned\((bucket_pointers.nextWriteOf\(bucket_0\)|de.wiesler.BucketPointers::bucketStart\(bucket_pointers, 1 \+ bucket_0\))\)'),('oss',)])
    W='bucket_pointers.nextWriteOf(bucket_0)'; BS='de.wiesler.BucketPointers::bucketStart(bucket_pointers, 1 + bucket_0)'
    for t in [W,BS]:
        g=cutkeep(p,g,'jmod(%s, 256) = 0'%t, r'modJint\(', dropL=r' -> |\\forall')
        if g is None: return False
    KP=r'^\s*bucket_pointers.nextWriteOf\(bucket_0\) = result_write|^\s*result_write = bucket_pointers.nextWriteOf|^\s*jmod|^\s*(begin \+ )?bucket_starts\[1 \+ bucket_0\] < |bucketStart\(bucket_pointers, 1 \+ bucket_0\) (<|>)|result_write (<|>)|^\s*de.wiesler.Buffers::blockAligned\(bucket_starts\[\s*1 \+ bucket_0\]\) = |^\s*bucket_starts\[(1 \+ )?bucket_0\] >= 0'
    return keepauto2(p,g,keepL=KP,steps=5000)
H['U/U/U/U/U/U/U/U/U/U/V/if b_2 false/Post (align_to_next_bl/U/U/U/U/if b_3 true/V']=h_b3_align
KOV=r'^\s*moduloInt\( result_write \+ buffers.bufferLen|^\s*(begin \+ )?bucket_starts\[(1 \+ )?bucket_0\] (<|>|<=|>=) |result_align_to_next_block (<|>|<=|>=) |^\s*begin \+ result_align_to_next_block <=|^\s*buffers.bufferLen\(bucket_0\) (<|>)=|^\s*result_write (<|>|<=|>=) |bucketStart\(bucket_pointers, (1 \+ )?bucket_0\) (<|>|<=|>=) |^\s*inRangeInt\(\s*(begin \+ )?(result_|bucket_starts)|^\s*begin (>|<)=|^\s*de.wiesler.BucketPointers::bucketStart\(bucket_pointers, bucket_0\) = result_align|^\s*bucket_starts\[bucket_0\] \* -1 \+ bucket_starts\[1 \+ bucket_0\] = |^\s*(begin \+ )?bucket_starts\[1 \+ bucket_0\] < begin \+ result_write|^\s*end (<|>)'
def ov_fix(p,g):
    """normal-overflow branch: demod the overflow_len equation"""
    g=rangefix(p,g,'result_write + buffers.bufferLen(bucket_0) + bucket_starts[1 + bucket_0] * -1',KOV,r'^\s*moduloInt\(\s*result_write \+ buffers.bufferLen\(bucket_0\) \+ bucket_starts\[1 \+ bucket_0\] \* -1\)$')
    if g is None: return None
    g=rangefix(p,g,'result_align_to_next_block + bucket_starts[bucket_0] * -1',KOV,r'^\s*moduloInt\(\s*result_align_to_next_block \+ bucket_starts\[bucket_0\] \* -1\)$')
    return g
KOV2=KOV+r'|^\s*result_write \+ buffers.bufferLen\(bucket_0\) \+ bucket_starts\[1 \+ bucket_0\] \* -1 = '
HS='begin + result_align_to_next_block + result_write * -1 + bucket_starts[1 + bucket_0]'
OL='result_write + bucket_starts[1 + bucket_0] * -1'
def ov_prep(p,g,addj=True,subj=False):
    g=ov_fix(p,g)
    if g is None: return None
    if subj and 'subJint(begin + result_align_to_next_block' in p.show(g):
        g=appall(p,g,'expand_subJint',r'^\s*subJint\(begin \+ result_align_to_next_block, result_write \+ bucket_starts\[1 \+ bucket_0\] \* -1\)$',5)
        KS=r'^\s*inRangeInt\(begin \+ result_align_to_next_block\)$|^\s*result_write \+ buffers.bufferLen\(bucket_0\) \+ bucket_starts\[1 \+ bucket_0\] \* -1 = |^\s*bucket_starts\[bucket_0\] \* -1 \+ bucket_starts\[1 \+ bucket_0\] = |^\s*result_write >= result_align_to_next_block$|^\s*buffers.bufferLen\(bucket_0\) >= 0$|^\s*inRangeInt\(begin \+ bucket_starts\[(1 \+ )?bucket_0\]\)$|^\s*begin >= 0$|^\s*bucket_starts\[bucket_0\] >= 0$'
        g=rangefix(p,g,'begin + result_align_to_next_block - (result_write + bucket_starts[1 + bucket_0] * -1)',KS,r'^\s*moduloInt\(\s*begin \+ result_align_to_next_block \+ result_write \* -1 \+ bucket_starts\[1 \+ bucket_0\]\)$')
        if g is None: return None
    if addj and 'addJint( %s'%HS.replace('bucket_starts[1','bucket_starts[ 1') in ' '.join(p.show(g).split()) or addj and ('addJint(%s'%HS) in p.show(g):
        g=cutdemod(p,g,'addJint(%s, %s) = begin + result_align_to_next_block'%(HS,OL), KOV2)
        if g is None: return None
    return g
def h_ov_arith(p,g):
    g=ov_prep(p,g,subj=True)
    if g is None: return False
    return keepauto2(p,g,keepL=KOV2)
OVP='U/U/U/U/U/U/U/U/U/U/V/if b_2 false/Post (align_to_next_bl/U/U/U/U/if b_3 true/U/if b_4 false/'
H[OVP+'U/U/U/V']=h_ov_arith
KS=r'^\s*inRangeInt\(begin \+ result_align_to_next_block\)$|^\s*result_write \+ buffers.bufferLen\(bucket_0\) \+ bucket_starts\[1 \+ bucket_0\] \* -1 = |^\s*bucket_starts\[bucket_0\] \* -1 \+ bucket_starts\[1 \+ bucket_0\] = |^\s*result_write >= result_align_to_next_block$|^\s*buffers.bufferLen\(bucket_0\) >= 0$|^\s*inRangeInt\(begin \+ bucket_starts\[(1 \+ )?bucket_0\]\)$|^\s*begin >= 0$|^\s*bucket_starts\[bucket_0\] >= 0$|^\s*(begin \+ )?bucket_starts\[1 \+ bucket_0\] < begin \+ result_write'
def ov_hs(p,g):
    g=ov_fix(p,g)
    if g is None: return None
    return rangefix(p,g,HS,KS)
def h_ov_hs(p,g):
    g=ov_hs(p,g)
    if g is None: return False
    if 'addJint(' in p.show(g):
        g=appallrep(p,g,'expand_addJint',r'^\s*addJint\(\s*'+fre(HS,1000)+r'\s*,\s*'+fre(OL,1000)+r'\s*\)$',5)
        g=rangefix(p,g,HS+' + ('+OL+')',KS)
        if g is None: return False
    return keepauto2(p,g,keepL=KOV2)
H[OVP+'U/U/U/U/V']=h_ov_hs
KS2=KS+r'|^\s*inRangeInt\(begin \+ result_write\)$|^\s*result_write <= |^\s*end (<|>)=|^\s*values.length (<|>)='
def h_ov_pre(p,g):
    g=ov_hs(p,g)
    if g is None: return False
    g=jfix(p,g,KS2)
    if g is None: return False
    return keepauto2(p,g,keepL=KS2+r'|^\s*bucket_starts\[1 \+ bucket_0\] >= 0$|^\s*(begin \+ )?result_align_to_next_block <= |^\s*wellFormed|created|^\s*values.length|^\s*result_write \+ buffers.bufferLen\(bucket_0\) \+ bucket_starts\[1 \+ bucket_0\] \* -1 = ',steps=12000)
H[OVP+'U/U/U/U/U/Pre (copy_nonoverlappi']=h_ov_pre
KHEAP=r'\$inv|^\s*wellFormed|= heapAfter_|^\s*!?\s*[\w.]+ = null|\$created|^\s*(begin \+ )?(result_|bucket_starts)|^\s*inRangeInt|^\s*begin|^\s*end'
def h_inv_after(p,g):
    for c in ['classifier','bucket_pointers']:
        for inv in ['\\$inv','\\$inv\\$lmtd']:
            if not re.search(c+r'\.'+inv+r'@heapAfter', ' '.join(seq(p,g)[1])): continue
            g2=depimpl(p,g,'R',r'.*'+c+r'\.'+inv+r'@heapAfter.*',r'^\s*'+c+r'\.'+inv+r'@heapAfter_\w+$',KHEAP)
            if g2 is None: return False
            g=g2
    return keepauto2(p,g,keepL=r'\$inv')
H[OVP+'U/U/U/U/U/Post (copy_nonoverlapp/V']=h_inv_after
HP='@heap[anon(arrayRange(values, begin, moduloInt(-1 + end)), anon_heap_LOOP_0<<anonHeapFunction>>)]'
def norm_heap(p,s):
    """rewrite moduloInt/addJint/subJint around begin/end/nextWriteOf@heap' using range facts; returns goal or None"""
    s=rangefix(p,s,'-1 + end',r'^\s*end (>|<)=|^\s*begin (>|<)=|^\s*inRangeInt\(end\)$')
    if s is None: return None
    s=appallrep(p,s,'expand_addJint',r'^\s*addJint\(begin, .*')
    s=appallrep(p,s,'expand_subJint',r'^\s*subJint\(end, begin\)$')
    s=appallrep(p,s,'moduloIntFixpoint',r'^\s*moduloInt\(.*')
    if 'moduloInt( begin + de.wiesler.BucketPointers::bucketStart(bucket_pointers, bucket_0))' in ' '.join(p.show(s).split()).replace('moduloInt(begin','moduloInt( begin'):
        s=rangefix(p,s,'begin + de.wiesler.BucketPointers::bucketStart(bucket_pointers, bucket_0)',r'^\s*de.wiesler.BucketPointers::bucketStart\(bucket_pointers, bucket_0\) = |^\s*inRangeInt\(begin \+ result_align_to_next_block\)$')
        if s is None: return None

    if 'moduloInt( begin + bucket_pointers.nextWriteOf(bucket_0) @heap' in ' '.join(p.show(s).split()).replace('moduloInt(begin','moduloInt( begin') and any(re.match(r'^\s*moduloInt\(\s*begin \+ result_write\) = begin \+ result_write$',x) for x in seq(p,s)[0]):
        s=appallrep(p,s,'applyEq',r'^\s*bucket_pointers.nextWriteOf\(bucket_0\) @heap\[anon.*')
        s=appallrep(p,s,'applyEq',r'^\s*moduloInt\(\s*begin \+ result_write\)$')
    if 'moduloInt( begin + bucket_pointers.nextWriteOf(bucket_0) @heap' in ' '.join(p.show(s).split()).replace('moduloInt(begin','moduloInt( begin'):
        s=rangefix(p,s,'begin + bucket_pointers.nextWriteOf(bucket_0)@heap[anon(arrayRange(values, begin, -1 + end), anon_heap_LOOP_0<<anonHeapFunction>>)]',r'nextWriteOf\(bucket_0\) @heap\[anon\(arrayRange\(values, begin, (moduloInt\(-1 \+ end\)|-1 \+ end)\), anon_heap_LOOP_0<<anonHeapFunction>>\)\] = result_write$|^\s*inRangeInt\(begin \+ (result_write|bucket_starts\[1 \+ bucket_0\])\)$|^\s*(begin \+ )?(result_write|result_align_to_next_block) (<|>)=|^\s*begin >= 0$|^\s*(begin \+ )?bucket_starts\[1 \+ bucket_0\] (<|>)=',modrx=r'^\s*moduloInt\(\s*begin \+ bucket_pointers.nextWriteOf\(bucket_0\) @heap.*\)$',dropL=r' -> |\\forall|bsum')
        if s is None: return None
    s=rangefix(p,s,'end - begin',r'^\s*inRangeInt\(begin \* -1 \+ end\)$')
    if s is None: return None
    s=appallrep(p,s,'moduloIntFixpoint',r'^\s*moduloInt\(.*')
    return s
def wcls(p,g,lo='begin + result_align_to_next_block',hi='begin + result_write',extra=''):
    """cut isClassOfSlice(values, lo, hi, bucket_0)@heap' = TRUE, proven from the loop invariant writtenElementsOfBucketClassified (no-overflow case)"""
    from lem import cutshow
    f='classifier.isClassOfSlice(values, %s, %s, bucket_0)%s = TRUE'%(lo,hi,HP)
    sh,use=cutshow(p,g,f)
    O={x for x,_ in p.goals()}-{sh}
    out=p.r.raw('INST %d allLeft L writtenElementsOfBucketClassified\\(classifier, values, begin, end, overflow, b\\) @heap\\[anon ||| t=bucket_0\n'%sh)
    s=nx(p,O)[0]
    s=discharge(p,s,r'^\s*inRangeInt\(bucket_0\) & bucket_0 < ')
    if s is None: p.r.raw('PRUNE %d\n'%g); return None
    s=prep(p,s,[('def','writtenElementsOfBucketClassified','BucketPointers',r'^\s*bucket_pointers.writtenElementsOfBucketClassified\(classifier, values, begin, end, overflow, bucket_0\) @heap\[anon.*'),('oss',)])
    K=r'^\s*\\if|bucketStart\(bucket_pointers, bucket_0\) = |nextWriteOf\(bucket_0\) @heap\[anon\(arrayRange\(values, begin, (moduloInt\(-1 \+ end\)|-1 \+ end)\), anon_heap_LOOP_0(<<anonHeapFunction>>)?\)\] = result_write$|^\s*moduloInt\( de.wiesler.BucketPointers::bucketStart\(bucket_pointers, bucket_0\) \+ bucket_pointers.writtenCountOfBucket|^\s*inRangeInt\(\s*begin (\* -1 )?\+|^\s*result_write (<|>)|^\s*begin|^\s*end|^\s*wellFormed'+extra
    s=norm_heap(p,s)
    if s is None: p.r.raw('PRUNE %d\n'%g); return None
    ok=keepauto2(p,s,keepL=K,steps=4000)
    if not ok: p.r.raw('PRUNE %d\n'%g); return None
    return use
OVPT='U/U/U/U/U/U/U/U/U/U/V/if b_2 false/Post (align_to_next_bl/U/U/U/U/if b_3 true/U/if b_4 true/'
H[OVPT+'U/U/U/U/Post (copy_nonoverlapp/U/U/Post (copy_nonoverlapp/V']=h_inv_after
KDEP=r'\$inv|^\s*wellFormed|= heapAfter_|^\s*!?\s*[\w.]+ = null|\$created|^\s*(begin \+ )?(result_|bucket_starts)|^\s*inRangeInt|^\s*begin|^\s*end|^\s*values.length|^\s*result_write \+ buffers.bufferLen\(bucket_0\) \+ bucket_starts\[1 \+ bucket_0\] \* -1 = |bucketStart\(bucket_pointers, (1 \+ )?bucket_0\) (=|<|>)'
def cls_after(p,g,obs='classifier.isClassOfSlice',heap='heapAfter_copy_nonoverlapping'):
    """R: obs(...)@heapAfter = TRUE; L has obs(...)@heap' = TRUE with same args; dependency step"""
    g=appallrep(p,g,'moduloIntFixpoint',r'^\s*moduloInt\(\s*begin \+ result_align_to_next_block\)$')
    g2=depimpl(p,g,'R',r'.*'+re.escape(obs)+r'.*@'+heap+r'.*',r'^\s*'+re.escape(obs)+r'\(.*\)\s*@'+heap+'$',KDEP,pre=lambda p,s: modfix(p,jfix(p,s,KDEP),KDEP))
    if g2 is None: return None
    return g2
def ov_norm(p,g):
    """ov_fix, then rewrite addJint(HS, OL) in the succedent to begin + result_align_to_next_block"""
    g=ov_fix(p,g)
    if g is None: return None
    if 'addJint' in ' '.join(seq(p,g)[1]):
        g=cutdemod(p,g,'addJint(%s, %s) = begin + result_align_to_next_block'%(HS,OL), KS)
        if g is None: return None
        g=appallrep(p,g,'applyEq@R',r'^\s*addJint\(\s*'+fre(HS,1000)+r'.*')
    return g
def h_ov_cls(p,g):
    g0=g
    g=ov_norm(p,g)
    if g is None: return False
    g=wcls(p,g)
    if g is None: return False
    g=cls_after(p,g)
    if g is None: return False
    return keepauto2(p,g,keepL=r'isClassOfSlice')
H[OVP+'U/U/U/U/U/Post (copy_nonoverlapp/U/V']=h_ov_cls

def wcnt(p,g,lo='begin + result_align_to_next_block',hi='begin + result_write'):
    """cut forall element; wEOBCE(..bucket_0, element) = countElement(values, lo, hi, element)@heap' (no-overflow case)"""
    from lem import cutshow
    f='\\forall int element; (bucket_pointers.writtenElementsOfBucketCountElement(values, begin, end, overflow, bucket_0, element) = de.wiesler.Functions.countElement(values, %s, %s, element)%s)'%(lo,hi,HP)
    sh,use=cutshow(p,g,f)
    O={x for x,_ in p.goals()}-{sh}
    p.st('rule allRight;',sh); s=nx(p,O)[0]
    out=p.r.raw('INST %d allLeft L writtenElementsOfBucketClassified\\(classifier, values, begin, end, overflow, b\\) @heap\\[anon ||| t=bucket_0\n'%s)
    s=nx(p,O)[0]
    s=discharge(p,s,r'^\s*inRangeInt\(bucket_0\) & bucket_0 < ')
    if s is None: p.r.raw('PRUNE %d\n'%g); return None
    sk=re.findall(r'element_\d+', ' '.join(seq(p,s)[1]))
    out=p.r.raw('INST %d allLeft L writtenElementsOfBucketCountElement\\(values, begin, end, overflow, bucket_0, element\\) @heap ||| t=%s\n'%(s,sk[-1]))
    s=nx(p,O)[0]
    s=discharge(p,s,r'^\s*inRangeInt\(element_\d+\)')
    if s is None: p.r.raw('PRUNE %d\n'%g); return None
    s=prep(p,s,[('np',),('def','writtenElementsOfBucketCountElement','BucketPointers',r'^\s*bucket_pointers.writtenElementsOfBucketCountElement\(values, begin, end, overflow, bucket_0, element_\d+\) @heap\[anon.*'),('oss',)])
    s=norm_heap(p,s)
    if s is None: p.r.raw('PRUNE %d\n'%g); return None
    K=r'^\s*\\if|writtenElementsOfBucketCountElement|bucketStart\(bucket_pointers, bucket_0\) = |nextWriteOf\(bucket_0\) @heap\[anon\(arrayRange\(values, begin, (moduloInt\(-1 \+ end\)|-1 \+ end)\), anon_heap_LOOP_0(<<anonHeapFunction>>)?\)\] = result_write$|^\s*moduloInt\( de.wiesler.BucketPointers::bucketStart\(bucket_pointers, bucket_0\) \+ bucket_pointers.writtenCountOfBucket|^\s*inRangeInt\(\s*begin (\* -1 )?\+|^\s*result_write (<|>)|^\s*begin|^\s*end|^\s*wellFormed'
    ok=keepauto2(p,s,keepL=K,steps=4000)
    if not ok: p.r.raw('PRUNE %d\n'%g); return None
    return use
def h_b3f(p,g):
    g=wcls(p,g)
    if g is None: return False
    g=wcnt(p,g)
    if g is None: return False
    K=r'isClassOfSlice\(values, begin \+ result_align|^\s*\\forall int element; \(\s*bucket_pointers.writtenElementsOfBucketCountElement|^\s*(begin \+ )?(result_|bucket_starts)|^\s*bucket_pointers.writtenCountOfBucket\(bucket_0\) =|^\s*begin|^\s*inRangeInt\(\s*begin'
    return keepauto2(p,g,keepL=K)
H['U/U/U/U/U/U/U/U/U/U/V/if b_2 false/Post (align_to_next_bl/U/U/U/U/if b_3 false/U']=h_b3f
KSPL=KDEP+r'|^\s*(begin \+ )?bucket_starts\[(1 \+ )?bucket_0\] (<|>)=|^\s*result_(write|align_to_next_block) (<|>)='
def h_split(p,g):
    g=ov_norm(p,g)
    if g is None: return False
    B=' '.join(seq(p,g)[1])
    if 'isClassOfSliceSplit' in B: n,c='isClassOfSliceSplit','Classifier'
    elif 'countElementSplit' in B: n,c='countElementSplit','Functions'
    else: return False
    O={x for x,_ in p.goals()}-{g}
    p.appat('Contract_axiom_for_%s_in_de_wiesler_%s'%(n,c),'R','.*%s.*'%n,'.*%s.*'%n,g=g)
    s=nx(p,O)[0]
    s=implkeep(p,s,r'.*'+n+r'.*',keepL=KSPL,nomod=True)
    if s is None: return False
    if s=='CLOSED': return True
    O={x for x,_ in p.goals()}-{s}
    p.safeauto(s,300)
    return not nx(p,O)
for suf in ['U/U/U/U/U/Post (copy_nonoverlapp/U/U/V','U/U/U/U/U/Post (copy_nonoverlapp/U/U/U/U/V']:
    pass
KT=KOV+r'|^\s*end (<|>)=?|^\s*begin (<|>)=|^\s*-?\d* ?\+? ?begin \+ result_write (<|>)=|^\s*inRangeInt\(\s*-?\d* ?\+? ?begin|^\s*end < begin \+ result_write$|^\s*result_write \+ buffers.bufferLen\(bucket_0\) \+ bucket_starts\[1 \+ bucket_0\] \* -1 = |^\s*bucket_starts\[bucket_0\] \* -1 \+ bucket_starts\[1 \+ bucket_0\] = '
def h_t_arith(p,g):
    g=modfix(p,g,KT)
    g=jfix(p,g,KT)
    if g is None: return False
    g=modfix(p,g,KT)
    return keepauto2(p,g,keepL=KT,steps=6000)
def h_t_align(p,g):
    g=conuse(p,g,'nextWriteOf','BucketPointers',r'^\s*bucket_pointers.nextWriteOf\(bucket_0\)$')
    if g is None: return False
    g=conuse(p,g,'bucketStart','BucketPointers',r'^\s*de.wiesler.BucketPointers::bucketStart\(bucket_pointers, bucket_0\)$')
    if g is None: return False
    g=prep(p,g,[('def','isBlockAligned','Buffers',r'.*isBlockAligned\((bucket_pointers.nextWriteOf\(bucket_0\)|de.wiesler.BucketPointers::bucketStart\(bucket_pointers, bucket_0\))\)'),('oss',)])
    W='bucket_pointers.nextWriteOf(bucket_0)'; BS='de.wiesler.BucketPointers::bucketStart(bucket_pointers, bucket_0)'
    for t in [W,BS]:
        g=cutkeep(p,g,'jmod(%s, 256) = 0'%t, r'modJint\(', dropL=r' -> |\\forall')
        if g is None: return False
    KP=r'^\s*bucket_pointers.nextWriteOf\(bucket_0\) = result_write|^\s*result_write = bucket_pointers.nextWriteOf|^\s*jmod|^\s*(begin \+ )?bucket_starts\[(1 \+ )?bucket_0\] < |bucketStart\(bucket_pointers, bucket_0\) = |result_write (<|>)|result_align_to_next_block (<|>)|^\s*begin \+ result_align_to_next_block <= begin \+ bucket_starts|^\s*bucket_starts\[(1 \+ )?bucket_0\] >= 0'
    return keepauto2(p,g,keepL=KP,steps=5000)
KCOPY=KSPL+r'|isClassOfSlice\(values|^\s*\\forall int i; \(\s*inRangeInt\(i\) & i < result_write'
def h_copy(p,g,heap='heapAfter_copy_nonoverlapping'):
    g=ov_norm(p,g)
    if g is None: return False
    g=prep(p,g,[('def','isClassOfSliceSplit','Classifier',r'^\s*classifier.isClassOfSliceSplit\(values, begin \+ result_align_to_next_block, begin \+ bucket_starts\[\s*1 \+ bucket_0\], begin \+ result_write, bucket_0\)\s*@'+heap+'$'),('oss',)])
    O={x for x,_ in p.goals()}-{g}
    p.appat('Contract_axiom_for_isClassOfSliceCopy_in_de_wiesler_Classifier','R','.*isClassOfSliceCopy.*','.*isClassOfSliceCopy.*',g=g)
    s=nx(p,O)[0]
    s=implkeep(p,s,r'.*isClassOfSliceCopy.*',keepL=KCOPY,nomod=True,pre=lambda p,s: appallrep(p,modfix(p,jfix(p,s,KSPL),KSPL),'expand_addJint',r'^\s*addJint\(.*'))
    if s is None: return False
    if s=='CLOSED': return True
    O={x for x,_ in p.goals()}-{s}
    p.safeauto(s,300)
    return not nx(p,O)
