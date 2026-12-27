H0=r'@heap\[anon\(\{\(bucket_pointers\.buffer, arr\(moduloInt\( 1 \+ moduloInt\( target_bucket \* 2\)\)\)\)\}, anon_heap_LOOP_0<<anonHeapFunction>>\)\]'
KL=r'moduloT_\d|nextWriteOf|lastReadOf|bucketStart|bucketSize|blockAligned|begin|inRangeInt|position|writtenCount'
BP='Contract_axiom_for_%s_in_de_wiesler_BucketPointers'
FACTS=[(BP%'nextWriteOf', r'bucket_pointers\.nextWriteOf\(target_bucket\) '+H0),
       (BP%'nextWriteOf', r'bucket_pointers\.nextWriteOf\(target_bucket\) @heapAfter_increment_write'),
       (BP%'lastReadOf', r'bucket_pointers\.lastReadOf\(target_bucket\) @heapAfter_increment_write'),
       (BP%'lastReadOf', r'bucket_pointers\.lastReadOf\(target_bucket\) '+H0),
       (BP%'bucketSize', r'de\.wiesler\.BucketPointers::bucketSize\(bucket_pointers, target_bucket\)'),
       ('Contract_axiom_for_blockAligned_in_de_wiesler_Buffers', r'de\.wiesler\.Buffers::blockAligned\(.*')]
def tryc(p,x,tn,rg):
    try: return p.contract(x,tn,rg)
    except SystemExit as e: return x
def defs(p,x):
    for tn,rg in [('Definition_axiom_for_writtenCountOfBucket_in_de_wiesler_BucketPointers', r'bucket_pointers\.writtenCountOfBucket\(target_bucket\).*'),
                  ('Definition_axiom_for_bucketSize_in_de_wiesler_BucketPointers', r'de\.wiesler\.BucketPointers::bucketSize\(bucket_pointers, target_bucket\)')]:
        for sd in ['R','L']:
            for k in range(3):
                y=p.app(x,tn,rg,side=sd,fail=False)
                if y==x: break
                x=y
    return x
def isopen(p,x): return x in {g for g,_ in p.goals()}
def arsolve(p,x,steps=8000,usedefs=False):
  try: return _arsolve(p,x,steps,usedefs)
  except SystemExit as e:
    if 'no goal' in str(e): return True
    print('ARS ERR', e); return x
def _arsolve(p,x,steps=8000,usedefs=False):
    if usedefs: x=defs(p,x)
    for tn,rg in FACTS:
        x=tryc(p,x,tn,rg)
    if p.tryauto(x,3000): return True
    # mfix every moduloInt / subJint / addJint not under anon
    for k in range(12):
        y=p.app(x,'expand_subJint', r'subJint\((?!.*anon).*', side='R', fail=False)
        if y==x: y=p.app(x,'expand_addJint', r'addJint\((?!.*anon).*', side='R', fail=False)
        if y==x: y=p.app(x,'expand_subJint', r'subJint\((?!.*anon).*', side='L', fail=False)
        if y==x: y=p.app(x,'expand_addJint', r'addJint\((?!.*anon).*', side='L', fail=False)
        if y==x: break
        x=y
    for k in range(12):
        done=False
        for sd in ['R','L']:
            try:
                y=p.mfix2(x, r'moduloInt\((?!.*anon)(?! ?\d+ \+ moduloInt).*', side=sd, keepL=KL)
                if not isopen(p,y): return True
                x=y; done=True; break
            except SystemExit as e: pass
        if not done: break
    return p.tryauto(x,steps) or x
