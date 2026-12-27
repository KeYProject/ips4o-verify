import sys; sys.path.insert(0, __file__.rsplit('/',1)[0]); from common import *
st=[PSN,
 r"HDefinition_axiom_for_elementsToReadCountClassEq_in_de_wiesler_BucketPointers@@^self_0.elementsToReadCountClassEq\(classifier, values, begin, end, b_0\) ?@heapAfter_BucketPointers = @@^self_0.elementsToReadCountClassEq",
 r"T^\\forall int i;.*bucket_starts\[j\]@heapAfter_classify_locally@@b_0",
 r"T^\\forall int b;.*self.indices\[b\]@heapAfter_classify_locally >= 0@@b_0",
 r"T^\\forall int b;.*self.indices\[b\]@heapAfter_classify_locally <= 256@@b_0",
 "A3000","D3000","M3000","A10000","D3000","A10000"]
sys.stdout.write(out([seg(sys.argv[1], st)]))
