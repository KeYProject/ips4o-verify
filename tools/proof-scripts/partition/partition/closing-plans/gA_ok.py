import sys; sys.path.insert(0, __file__.rsplit('/',1)[0]); from common import *
KA = "~block_0|l_2|^begin|^end"
C1 = "de.wiesler.Classifier::isClassifiedBlock(heapAfter_classify_locally, classifier, values, begin + block_0 * 256, begin + block_0 * 256 + 256) = TRUE"
C2 = "de.wiesler.Classifier::isClassifiedBlock(heapAfter_BucketPointers, classifier, values, begin + block_0 * 256, begin + block_0 * 256 + 256) = TRUE"
st = [PSN,
 "K!3000" + KA + "@@(2147483648 + begin + block_0 * 256) / 4294967296 = 0",
 "K!3000" + KA + "@@(-2147483392 + begin + block_0 * 256) / 4294967296 = -1",
 "K!3000" + KA + "@@moduloInt(1 + block_0) = 1 + block_0",
 "K!3000" + KA + "@@(2147483648 + begin + (1 + block_0) * 256) / 4294967296 = 0",
 "K!3000" + KA + "@@begin + block_0 * 256 >= 0 & begin + block_0 * 256 + 256 <= 2147483391",
 "K!3000~isClassifiedBlock|block_0@@" + C1,
 "J1@@" + C2,
 r"WisClassifiedBlock\(values, begin \+ block_0 \* 256, begin \+ block_0 \* 256 \+ 256\) @heapAfter_BucketPointers = TRUE",
 r"BS:isClassifiedBlock\(values, begin \+ block_0 \* 256, begin \+ block_0 \* 256 \+ 256\) @heapAfter_BucketPointers@@^classifier.isClassifiedBlock\(.*@heapAfter_BucketPointers$@@heapAfter_classify_locally",
 "A20000",
 "W", "A5000",
]
sys.stdout.write(out([seg("63095", st)]))
