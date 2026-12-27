# 155664 (cleanup precondition at heapAfter_permute): per-subgoal plans G1..G7; PRE = sortedness cuts
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from sst import scut
PSN = 'SCLASS_AXIOM_OPTIONS_KEY=CLASS_AXIOM_OFF;;;SQUERYAXIOM_OPTIONS_KEY=QUERYAXIOM_OFF;;;SDEP_OPTIONS_KEY=DEP_ON;;;SNON_LIN_ARITH_OPTIONS_KEY=NON_LIN_ARITH_DEF_OPS;;;SSPLITTING_OPTIONS_KEY=SPLITTING_OFF;;;SQUANTIFIERS_OPTIONS_KEY=QUANTIFIERS_NON_SPLITTING'
NEG1=r"W!isValidBucketStarts|blockAligned|isClassOfSlice\(self.buffer|writtenElementsOfBucketClassified|writtenCountOfBucket\(b_0\)@heapAfter_permute =|bufferSizeForBucketLen"
G1=[r"WtoReadCountOfBucket\(b_0\)@heapAfter_permute = 0",
    r"HDefinition_axiom_for_toReadCountOfBucket_in_de_wiesler_BucketPointers@@S:toReadCountOfBucket\(b_0\)@@^self_0.toReadCountOfBucket",
    r"T^\\forall int b;.*nextWriteOf\(b\)@heapAfter_permute >= self_0.lastReadOf\(b\)@@b_0", NEG1,
    r"Zb_0|null|wellFormed|self_0.buffer|heapAfter_permute|anon_heap_permute", "SCLASS_AXIOM_OPTIONS_KEY=CLASS_AXIOM_DELAYED", "A3000",
    "D3000", "M3000", "A3000", "SCLASS_AXIOM_OPTIONS_KEY=CLASS_AXIOM_OFF", "W"]
G3=[r"WwrittenElementsOfBucketClassified|isClassOfSlice\(storage.overflow",
    r"HDefinition_axiom_for_writtenElementsOfBucketClassified_in_de_wiesler_BucketPointers@@S:writtenElementsOfBucketClassified@@^self_0.writtenElementsOfBucketClassified",
    "A50", r"T^\\forall int b;.*isClassOfSlice\(storage.overflow, 0, 256, b\)@@b_0", "A3000",
    r"Zb_0|^begin|^end|bucketStart|nextWriteOf|writtenCountOfBucket|isClassOfSlice|null|wellFormed|values.length|quotient", "D3000", "M3000", "A3000", "W"]
G7W=r"WbucketStart\(self_0, b_0\)"
G7=[G7W,
    r"HContract_axiom_for_blockAligned_in_de_wiesler_Buffers@@S:blockAligned@@^de.wiesler.Buffers::blockAligned", "A200",
    r"HDefinition_axiom_for_blockAligned_in_de_wiesler_Buffers@@^de.wiesler.Buffers::blockAligned\(bucket_starts\[b_0\]@@^de.wiesler.Buffers::blockAligned",
    r"HDefinition_axiom_for_blockAligned_in_de_wiesler_Buffers@@^de.wiesler.Buffers::blockAligned\(bucket_starts\[b_0\]@@^de.wiesler.Buffers::blockAligned",
    r"HDefinition_axiom_for_blockAligned_in_de_wiesler_Buffers@@S:blockAligned@@^de.wiesler.Buffers::blockAligned",
    r"T^\\forall int b;.*binaryAnd.*bucketStart\(self_0, b\)@@b_0", "A3000",
    r"Zb_0|bucket_starts|bucketStart|binaryAnd|self_0.buffer|wellFormed|heapAfter|anon_heap|null|^begin|^end|quotient|l_", "D3000", "M3000", "A3000", "W"]
G5W=r"WbufferSizeForBucketLen|self.bufferLen\(b_0\)@heapAfter_classify_locally ="
NEG5=r"W!toReadCountOfBucket|isValidBucketStarts|blockAligned|isClassOfSlice\(self.buffer|writtenElementsOfBucketClassified|writtenCountOfBucket\(b_0\)@heapAfter_permute ="
G5=[G5W]+scut("b_0","1 + b_0",G5W)+scut("1 + b_0","result_num_buckets",G5W)+[
    r"HDefinition_axiom_for_bufferSizeForBucketLen_in_de_wiesler_Buffers@@S:bufferSizeForBucketLen@@^de.wiesler.Buffers::bufferSizeForBucketLen",
    r"T^\\forall int b;.*self.bufferLen\(b\)@heapAfter_classify_locally = 256 \|@@b_0",
    r"T^\\forall int b; \( \( b <= -1.*jmod@@b_0", NEG5, "A3000",
    r"Zb_0|bucket_starts|bufferLen|quotient|null|wellFormed|^begin|^end|jmod|jdiv|%", "D3000", "M3000", "A3000", "W"]
G4W=r"WwrittenCountOfBucket\(b_0\)@heapAfter_permute =|nextWriteOf\(b_0\)@heapAfter_permute"
G4=[G4W]+scut("b_0","1 + b_0",G4W)+scut("1 + b_0","result_num_buckets",G4W)+[
    r"HDefinition_axiom_for_writtenCountOfBucket_in_de_wiesler_BucketPointers@@S:writtenCountOfBucket\(b_0\)@@^self_0.writtenCountOfBucket",
    r"T^\\forall int b;.*bsum\{int b_1;\}.*nextWriteOf\(b\)@heapAfter_permute@@b_0",
    r"T^\\forall int bucket;.*elementsToReadCountClassEq@@b_0",
    r"T^\\forall int b;.*bufferLen\(b\) ?@heapAfter_classify_locally \+ classifier.countClassOfSliceEq@@b_0",
    r"HDefinition_axiom_for_elementsToReadCountClassEq_in_de_wiesler_BucketPointers@@^self_0.elementsToReadCountClassEq\(classifier, values, begin, end, b_0\)@@^self_0.elementsToReadCountClassEq",
    "A200",
    r"BcountClassOfSliceEq\(values, begin, l_2 \* 256 \+ begin, b_0\) ?@heapAfter_BucketPointers@@^classifier.countClassOfSliceEq\(values, begin, l_2 \* 256 \+ begin, b_0\)@@heapAfter_classify_locally",
    "A100", "R10", "A3000",
    r"Zb_0|bucket_starts|bufferLen|quotient|null|wellFormed|^begin|^end|nextWriteOf|bucketStart|countClassOfSliceEq|bsum|heapAfter|anon_heap|created", "D3000", "M3000", "A3000", "W"]
G6=[r"WisValidBucketStarts\(bucket_starts|isSortedSliceTransitive\(bucket_starts|bucket_starts\[0\]@heapAfter_permute",
    r"HDefinition_axiom_for_isValidBucketStarts_in_de_wiesler_Functions@@S:isValidBucketStarts\(bucket_starts@@^de.wiesler.Functions.isValidBucketStarts",
    "A50", "R10", "A1000", r"WisSortedSliceTransitive\(bucket_starts", "A300",
    r"BS:isSortedSliceTransitive\(bucket_starts@@^de.wiesler.Functions.isSortedSliceTransitive@@heapAfter_classify_locally", "A100", "R10", "A3000",
    r"Warr_[0-9]+<<selectSK>> = 0|bucket_starts\[0\]@heapAfter_permute", "A3000", "W"]
G2=[r"WisClassOfSlice\(self.buffer, b_0 \* 256", r"T^\\forall int b; \( classifier.isClassOfSlice\(self.buffer@@b_0", "A200",
    r"BS:isClassOfSlice\(self.buffer@@^classifier.isClassOfSlice\(self.buffer@@heapAfter_classify_locally", "A100", "R10", "A3000", "W"]
subs={'G1':G1,'G3':G3,'G7':G7,'G6':G6,'G2':G2,'G4':G4,'G5':G5}
sel=sys.argv[1].split(',') if len(sys.argv)>1 else ['G2','G6','G1','G3','G7','G5','G4']
p=[PSN,'W']+scut('0','b_0','W')+scut('b_0','result_num_buckets','W')
for k in sel: p+=subs[k]
print(';;;'.join(p))
