HL0='heap[anon( overflow.* \\cup swap_1.* \\cup swap_2.* \\cup bucket_pointers.buffer.* \\cup arrayRange(values, begin, moduloInt( -1 + end)), anon_heap_LOOP_0<<anonHeapFunction>>)]'
HL1='[anon( overflow.* \\cup swap_1.* \\cup swap_2.* \\cup bucket_pointers.buffer.* \\cup arrayRange(values, begin, moduloInt( -1 + end)), anon_heap_LOOP_1<<anonHeapFunction>>)]'
def nice(f):
    f=f.replace('moduloInt(-1','moduloInt( -1')
    return f.replace(HL0+' '+HL1,'H1').replace(HL0+HL1,'H1').replace(HL0,'H0').replace('heapAfter_copy_nonoverlapping','HC').replace('heapAfter_decrement_read','HD').replace('heapAfter_place_block','HP')
K_AR=r'NONE'
HP={'H1':r' ?@heap ?\[anon.*LOOP_1<<anonHeapFunction>>\)\]','H0':r' ?@heap ?\[anon(?!.*LOOP_1).*LOOP_0<<anonHeapFunction>>\)\]','HC':r' ?@heapAfter_copy_nonoverlapping','HD':r' ?@heapAfter_decrement_read','HP':r' ?@heapAfter_place_block','h':''}
