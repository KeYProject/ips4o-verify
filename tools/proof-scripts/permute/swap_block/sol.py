# swap_block solution functions keyed by goal PATH (serials stripped). Run via go.py/dev.py against a Repl5 (Repl5-forms.java adds FORMS). Paths point to the scratch dir wjS2-tmp; the partial proof needs countBucketElementsEverywhere-bigint.patch applied.
SOL={}
def s_init(p,g):
    def f(p,x):
        t=tail(p,x)
        if 'disjointBucketsLemma' in t: return p.att(x,'Contract_axiom_for_disjointBucketsLemma_in_de_wiesler_BucketPointers',r'bucket_pointers\.disjointBucketsLemma.*')
        if 'bucketStart' in t: return p.att(x,'Definition_axiom_for_bucketStart_in_de_wiesler_BucketPointers',r'de\.wiesler\.BucketPointers::bucketStart.*')
        return False
    return p.solve_leaves(g,f)
SOL['Validity']=s_init
def s_A0(p,g):
    def f(p,x):
        x=p.lemma(x,'de.wiesler.BucketPointers::blockAlignedInRange(moduloInt(end - begin))','BucketPointers')
        x=p.contract(x,'Contract_axiom_for_blockAligned_in_de_wiesler_Buffers',r'de\.wiesler\.Buffers::blockAligned.*',side='L')
        return p.tryauto(x, 8000)
    return p.solve_leaves(g,f)
SOL['Usage / Validity']=s_A0
FA_CNT=r'^\\forall int b; .*countBucketElementsEverywhere\(values, begin, end, b, bucket_pointers, classifier\) @heap\[anon'
FA_PRE=r'^\\forall int b; .*elementsToReadOfBucketBlockClassified.*bucketSize'
H0=r'@heap\[anon\(\{\(bucket_pointers\.buffer, arr\(moduloInt\( 1 \+ moduloInt\( target_bucket \* 2\)\)\)\)\}, anon_heap_LOOP_0<<anonHeapFunction>>\)\]'
KL_W=r'moduloT_\d|nextWriteOf|bucketStart|bucketSize|blockAligned|begin >= 0|inRangeInt'
def s_2(p,g):
    def f(p,x):
        x=p.app(x,'Definition_axiom_for_writtenCountOfBucket_in_de_wiesler_BucketPointers', r'bucket_pointers\.writtenCountOfBucket\(target_bucket\) '+H0, side='R')
        x=p.contract(x,'Contract_axiom_for_nextWriteOf_in_de_wiesler_BucketPointers', r'bucket_pointers\.nextWriteOf\(target_bucket\) '+H0, side='R')
        x=p.app(x,'expand_subJint', r'subJint\(bucket_pointers.*', side='R')
        x=p.mfix2(x, r'moduloInt\( ?bucket_pointers\.nextWriteOf.*', side='R', keepL=KL_W)
        x=p.rangeof(x, 'de.wiesler.BucketPointers::bucketSize(bucket_pointers, target_bucket)', 'Definition_axiom_for_bucketSize_in_de_wiesler_BucketPointers', r'de\.wiesler\.BucketPointers::bucketSize.*')
        x=p.contract(x,'Contract_axiom_for_bucketSize_in_de_wiesler_BucketPointers', r'de\.wiesler\.BucketPointers::bucketSize\(bucket_pointers, target_bucket\)', side='R')
        x=p.app(x,'expand_subJint', r'subJint\(.*', side='R')
        x=p.mfix2(x, r'moduloInt\(.*', side='R', keepL=KL_W)
        x=p.allinst(x, FA_CNT, 'target_bucket')
        x=p.allinst(x, FA_PRE, 'target_bucket')
        for k in range(3):
            x=p.app(x,'Definition_axiom_for_countBucketElementsEverywhere_in_de_wiesler_Permute', r'de\.wiesler\.Permute\.countBucketElementsEverywhere\(values, begin, end, target_bucket.*', side='L', fail=False)
        x=p.contract(x,'Contract_axiom_for_elementsToReadCountClassEq_in_de_wiesler_BucketPointers', r'bucket_pointers\.elementsToReadCountClassEq\(classifier, values, begin, end, target_bucket\) '+H0, side='L')
        x=p.expand(x, ['writtenCountOfBucket'], side='L')
        return p.tryauto(x, 8000)
    return p.solve_leaves(g,f)
SOL['Usage / Usage / Invariant Preserved and Used / if true true / Usage / Validity']=s_2

def s_wc(p,g):
    def f(p,x):
        x=p.app(x,'Definition_axiom_for_writtenCountOfBucket_in_de_wiesler_BucketPointers', r'bucket_pointers\.writtenCountOfBucket\(target_bucket\) '+H0, side='R')
        x=p.contract(x,'Contract_axiom_for_nextWriteOf_in_de_wiesler_BucketPointers', r'bucket_pointers\.nextWriteOf\(target_bucket\) '+H0, side='R')
        x=p.app(x,'expand_subJint', r'subJint\(bucket_pointers.*', side='R')
        x=p.mfix2(x, r'moduloInt\( ?bucket_pointers\.nextWriteOf.*', side='R', keepL=KL_W)
        if 'bucketSize' in _target(p,x)[0]:
            x=p.contract(x,'Contract_axiom_for_bucketSize_in_de_wiesler_BucketPointers', r'de\.wiesler\.BucketPointers::bucketSize\(bucket_pointers, target_bucket\)', side='R')
            x=p.app(x,'expand_subJint', r'subJint\(.*', side='R', fail=False)
            if 'moduloInt' in _target(p,x)[0]: x=p.mfix2(x, r'moduloInt\(.*', side='R', keepL=KL_W)
            else:
                x=p.app(x,'Definition_axiom_for_bucketSize_in_de_wiesler_BucketPointers', r'de\.wiesler\.BucketPointers::bucketSize.*', side='R')
                x=p.app(x,'expand_subJint', r'subJint\(.*', side='R')
                x=p.mfix2(x, r'moduloInt\(.*', side='R', keepL=KL_W)
        return p.tryauto(x, 5000)
    return p.solve_leaves(g,f)

SOL['Usage / Usage / Invariant Preserved and Used / if true true / Validity']=s_wc
