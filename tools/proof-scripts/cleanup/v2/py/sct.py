from hd import *
def sc_pre(p,g):
    O={x for x,_ in p.goals()}-{g}
    p.st('rule allRight;',g); g=nx(p,O)[0]
    p.st('rule impRight;',g); g=nx(p,O)[0]
    g=prep(p,g,[('def','writtenElementsOfBucketCountElement','BucketPointers',r'.*writtenElementsOfBucketCountElement\(values, begin, end, overflow, bucket_0, element_\d+\)$'),('oss',)])
    BS='de.wiesler.BucketPointers::bucketStart(bucket_pointers, bucket_0)'
    g=cutkeep(p,g,'bucket_pointers.nextWriteOf(bucket_0) = %s'%BS, r'result_write', dropL=r' -> |\\forall|@')
    g=conuse(p,g,'countElement','Functions',r'.*countElement\(values, .*')
    return g
