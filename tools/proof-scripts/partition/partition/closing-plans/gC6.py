import sys; sys.path.insert(0, __file__.rsplit('/',1)[0]); from common import *
K1 = "de.wiesler.BucketPointers::elementsToReadCountClassEq(heapAfter_BucketPointers, self_0, classifier, values, begin, end, b_0) = de.wiesler.Classifier::countClassOfSliceEq(heapAfter_classify_locally, classifier, values, begin, l_2*256+begin, b_0)"
KA = "de.wiesler.BucketPointers::writtenCountOfBucket(heapAfter_permute, self_0, b_0) = de.wiesler.BucketPointers::elementsToReadCountClassEq(heapAfter_BucketPointers, self_0, classifier, values, begin, end, b_0)"
PRE = [PSN, "R30", "A3000", "R30", "A3000"]
st6 = [
 r"WwrittenCountOfBucket\(b_0\) ?@heapAfter_permute \* -1",
 r"T^\\forall int bucket;.*elementsToReadCountClassEq\(@@b_0",
 r"T^\\forall int b;.*countClassOfSliceEq\(values, begin, l_2 \* 256 \+ begin, b\) ?@heapAfter_classify_locally \* -1@@b_0",
 r"BelementsToReadCountClassEq\(classifier, values, begin, end, b_0\)@@countClassOfSliceEq\(values, begin, l_2 \* 256 \+ begin, b_0\) ?@heapAfter_BucketPointers@@heapAfter_classify_locally",
 r"HContract_axiom_for_countClassOfSliceEq_in_de_wiesler_Classifier@@countClassOfSliceEq\(values, begin, l_2 \* 256 \+ begin, b_0\) ?@heapAfter_classify_locally@@^classifier.countClassOfSliceEq\(values, begin, l_2 \* 256 \+ begin, b_0\) ?@heapAfter_classify_locally",
 "K!5000@@" + K1,
 r"BS:writtenCountOfBucket@@^self.bufferLen\(b_0\) ?@heapAfter_permute$@@heapAfter_classify_locally",
 r"HDefinition_axiom_for_bufferLen_in_de_wiesler_Buffers@@bufferLen\(b_0\) ?@heapAfter_permute = self.bufferLen\(b_0\) ?@heapAfter_classify_locally@@^self.bufferLen\(b_0\) ?@heapAfter_classify_locally",
 r"HDefinition_axiom_for_isSortedSliceTransitive_in_de_wiesler_Functions@@isSortedSliceTransitive\(bucket_starts, 0, 1 \+ result_num_buckets\) ?@heapAfter_classify_locally@@^de.wiesler.Functions.isSortedSliceTransitive",
 "J1@@" + KA,
 r"WwrittenCountOfBucket\(b_0\) ?@heapAfter_permute = self_0.elementsToReadCountClassEq",
 r"T^\\forall int b;.*bsum\{int b_1;\}\(0, result_num_buckets, self_0.elementsToReadOfBucketCountClassEq.*nextWriteOf\(b\)@@b_0",
 r"HDefinition_axiom_for_writtenCountOfBucket_in_de_wiesler_BucketPointers@@S:writtenCountOfBucket@@^self_0.writtenCountOfBucket\(b_0\) ?@heapAfter_permute$",
 r"HDefinition_axiom_for_elementsToReadCountClassEq_in_de_wiesler_BucketPointers@@elementsToReadCountClassEq\(classifier, values, begin, end, b_0\) ?@heapAfter_BucketPointers = classifier@@^self_0.elementsToReadCountClassEq\(classifier, values, begin, end, b_0\) ?@heapAfter_BucketPointers",
 r"WsubJint\(self_0.nextWriteOf\(b_0\)", "A3000", "D2000", "A3000",
 r"WL:writtenCountOfBucket\(b_0\) ?@heapAfter_permute = self_0.elementsToReadCountClassEq",
 "A20",
 r"T^\\forall int i;.*bucket_starts\[j\]@heapAfter_classify_locally@@0",
 r"T^\\forall int i;.*bucket_starts\[j\]@heapAfter_classify_locally@@b_0",
 r"Zbucket_starts\[0\]|self.indices|storage\.|num_buckets|writtenCountOfBucket|bufferLen|^classifier.\$inv|^self.\$inv|^arr_[0-9]+<<selectSK>> = |\$created|^result_num_buckets [<>]=|= bucket_starts|bucket_starts =|null|bucket_starts\[j\]|anon\(|self_0.buffer|b_0|^l_2|^begin|^end|l_2 \* 256|countClassOfSliceEq|wellFormed|heapAfter_BucketPointers\]|heapAfter_permute\]|disjoint",
 "A3000", "D3000", "M3000", "A10000", "D3000", "M3000", "A10000",
 "SSPLITTING_OPTIONS_KEY=SPLITTING_NORMAL", "A20000", "SSPLITTING_OPTIONS_KEY=SPLITTING_OFF",
]
if __name__ == "__main__":
    sys.stdout.write(out([seg("304776", PRE + st6)]))
