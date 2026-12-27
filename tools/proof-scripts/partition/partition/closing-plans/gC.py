import sys; sys.path.insert(0, __file__.rsplit('/',1)[0]); from common import *
st = [PSN, "R30", "A3000", "R30", "A3000",
 # toRead
 r"WtoReadCountOfBucket\(b_0\) ?@heapAfter_permute = 0",
 r"T^\\forall int b;.*self_0.nextWriteOf\(b\) ?@heapAfter_permute >= self_0.lastReadOf\(b\) ?@heapAfter_permute@@b_0",
 r"HDefinition_axiom_for_toReadCountOfBucket_in_de_wiesler_BucketPointers@@S:toReadCountOfBucket@@^self_0.toReadCountOfBucket",
 r"W\\if \( self_0.nextWriteOf\(b_0\) ?@heapAfter_permute < self_0.lastReadOf", "A2000",
 # writtenElements
 r"WwrittenElementsOfBucketClassified\(classifier, values, begin, end, storage.overflow, b_0\)",
 r"T^\\forall int b;.*isClassOfSlice\(storage.overflow, 0, 256, b\)@@b_0",
 r"HDefinition_axiom_for_writtenElementsOfBucketClassified_in_de_wiesler_BucketPointers@@S:writtenElementsOfBucketClassified@@^self_0.writtenElementsOfBucketClassified",
 r"W\\if \(\\if \( subJint\(end, begin\) < self_0.nextWriteOf\(b_0\)", "A3000",
 # blockAligned
 r"WblockAligned\(bucket_starts\[b_0\]",
 r"T^\\forall int b;.*binaryAnd.*bucketStart\(self_0, b\)@@b_0",
 r"HDefinition_axiom_for_blockAligned_in_de_wiesler_Buffers@@S:blockAligned@@^de.wiesler.Buffers::blockAligned",
 r"WandJint\(subJint\(addJint\(bucket_starts\[b_0\]", "A3000",
 # isValid
 r"WisValidBucketStarts\(bucket_starts, result_num_buckets\) ?@heapAfter_permute",
 r"BS:isValidBucketStarts@@^de.wiesler.Functions.isValidBucketStarts.*@heapAfter_permute@@heapAfter_classify_locally",
 r"HDefinition_axiom_for_isValidBucketStarts_in_de_wiesler_Functions@@S:isValidBucketStarts@@^de.wiesler.Functions.isValidBucketStarts",
 r"W2 <= result_num_buckets & result_num_buckets < bucket_starts.length",
 r"BS:2 <= result_num_buckets@@^de.wiesler.Functions.isSortedSliceTransitive\(bucket_starts.*@heapAfter_permute@@heapAfter_classify_locally", "A3000",
 # bufferLen = bufferSize
 r"Wself.bufferLen\(b_0\) ?@heapAfter_permute = de.wiesler.Buffers::bufferSizeForBucketLen",
 r"T^\\forall int b;.*self.bufferLen\(b\) ?@heapAfter_classify_locally = 256 \|@@b_0",
 r"T^\\forall int b;.*<= -256 \+ bucket_starts\[b\]@heapAfter_classify_locally \* -1@@b_0",
 r"T^\\forall int b;.*% 4294967296 = 2147483648 \|@@b_0",
 r"BS:bufferLen@@^self.bufferLen\(b_0\) ?@heapAfter_permute@@heapAfter_classify_locally",
 r"HDefinition_axiom_for_bufferSizeForBucketLen_in_de_wiesler_Buffers@@S:bufferSizeForBucketLen@@^de.wiesler.Buffers::bufferSizeForBucketLen",
 r"Wself.bufferLen\(b_0\) ?@heapAfter_permute = \\if",
 "A3000", "D3000", "M3000", "A5000",
 r"W\\then \(256\) \\else",
 r"ZbufferLen|quotient_27|quotient_18|bucket_starts\[b_0\]|bucket_starts\[1 \+ b_0\]",
 "SSPLITTING_OPTIONS_KEY=SPLITTING_NORMAL", "A5000", "SSPLITTING_OPTIONS_KEY=SPLITTING_OFF",
 # isClassOfSlice buffer
 r"WisClassOfSlice\(self.buffer, b_0 \* 256",
 r"T^\\forall int b;.*classifier.isClassOfSlice\(self.buffer, b \* 256@@b_0",
 r"BS:isClassOfSlice\(self.buffer@@^self.bufferLen\(b_0\) ?@heapAfter_permute$@@heapAfter_classify_locally",
 r"HContract_axiom_for_bufferLen_in_de_wiesler_Buffers@@self.bufferLen\(b_0\) ?@heapAfter_classify_locally@@^self.bufferLen\(b_0\) ?@heapAfter_classify_locally",
 "A1000", "D3000", "A1000",
 r"BS:isClassOfSlice\(self.buffer@@^classifier.isClassOfSlice\(self.buffer.*@heapAfter_permute$@@heapAfter_classify_locally",
 "A3000",
]
if __name__ == "__main__": sys.stdout.write(out([seg("304776", st)]))
