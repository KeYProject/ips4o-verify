FA_CNT=r'^\\forall int b; .*countBucketElementsEverywhere\(values, begin, end, b, bucket_pointers, classifier\) @heap\[anon'
FA_PRE=r'^\\forall int b; .*elementsToReadOfBucketBlockClassified.*bucketSize'
H0=r'@heap\[anon\(\{\(bucket_pointers\.buffer, arr\(moduloInt\( 1 \+ moduloInt\( target_bucket \* 2\)\)\)\)\}, anon_heap_LOOP_0<<anonHeapFunction>>\)\]'
KL_W=r'moduloT_\d|nextWriteOf|bucketStart|bucketSize|blockAligned|begin >= 0|inRangeInt'
