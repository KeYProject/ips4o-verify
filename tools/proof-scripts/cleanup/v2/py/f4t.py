import hd,k
from hd import *
def f4pre(p,g):
    O={x for x,_ in p.goals()}-{g}
    out=p.r.raw('INST %d allLeft L toReadCountOfBucket\\(b\\) ||| t=bucket_0\n'%g)
    g=nx2(p,O)[0]
    g=discharge(p,g,r'^inRangeInt\(bucket_0\)')
    g=conuse(p,g,'bufferLen','Buffers',r'^\s*buffers.bufferLen\(bucket_0\)$')
    g=conuse(p,g,'bucketStart','BucketPointers',r'.*bucketStart\(bucket_pointers, 1 \+ bucket_0\)')
    return g
KM=r'^\s*moduloInt\( bucket_starts\[bucket_0\] \* -1 \+ bucket_starts\[|^\s*bucket_starts\[(1 \+ )?bucket_0\] (>|<)|^\s*bucket_starts\[result_num|^\s*begin (>|<)|^\s*end (>|<)|^\s*0 <= buffers.bufferLen|bufferLen\(bucket_0\) <=|writtenCountOfBucket\(bucket_0\) =|bucketStart\(bucket_pointers, (1 \+ )?bucket_0\) (<|>)|result_write (<|>)|^\s*moduloInt\(1 \+ bucket_0\)|^\s*inRangeInt\( begin \+ de.wiesler.BucketPointers::bucketStart\(bucket_pointers, 1|^\s*inRangeInt\(result_write'
def f4t(p,g0=13217,steps=8000):
    g=f4pre(p,g0)
    W='bucket_pointers.writtenCountOfBucket(bucket_0)'; L='buffers.bufferLen(bucket_0)'
    r=cutkeep(p,g,'%s + %s <= 2147483647'%(W,L), KM, steps=steps, dropL=r' -> |\\forall|@|bsum', debug=True)
    print('R',r)
    if isinstance(r,list):
        A,B=seq(p,r[0]); print('\n'.join(A)); print('==>',B)
    p.r.raw('PRUNE %d\n'%g0)
def f4u(p,g0=13217,steps=6000,keep=True):
    g=f4pre(p,g0)
    W='bucket_pointers.writtenCountOfBucket(bucket_0)'; L='buffers.bufferLen(bucket_0)'
    sh,use=cutshow(p,g,'%s + %s <= 2147483647'%(W,L))
    O={x for x,_ in p.goals()}-{sh}
    p.r.raw('HIDE %s L ^(?!.*(%s)).*\n'%(sh, KM)); s=nx(p,O)[0]
    p.r.raw('HIDE %s L .*( -> |\\\\forall|@|bsum).*\n'%s); s=nx(p,O)[0]
    p.r.raw('HIDE %s R ^(?!.*(2147483647)).*\n'%s); s=nx(p,O)[0]
    s=appall(p,s,'expand_moduloInteger',r'^\s*moduloInt\(\s*bucket_pointers.writtenCountOfBucket.*',3)
    p.r.raw('NOTACLET expand_moduloInteger %d\n'%s)
    p.safeauto(s,steps)
    left=nx(p,O)
    print('LEFT',left)
    if left:
        A,B=seq(p,left[0]); print('\n'.join(A)); print('==>',B)
    if not keep or left: p.r.raw('PRUNE %d\n'%g0)
    return use if not left else None
