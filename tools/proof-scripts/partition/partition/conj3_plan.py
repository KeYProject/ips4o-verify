# 176508 conj3 (elementsToReadCountClassEq(b_0)@hBP <= bucketSize(b_0)); base: subtree after segment 176508 C1,C2,C3-T steps
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from sst import scut
PSN = 'SCLASS_AXIOM_OPTIONS_KEY=CLASS_AXIOM_OFF;;;SQUERYAXIOM_OPTIONS_KEY=QUERYAXIOM_OFF;;;SDEP_OPTIONS_KEY=DEP_ON;;;SNON_LIN_ARITH_OPTIONS_KEY=NON_LIN_ARITH_DEF_OPS;;;SSPLITTING_OPTIONS_KEY=SPLITTING_OFF;;;SQUANTIFIERS_OPTIONS_KEY=QUANTIFIERS_NON_SPLITTING'
B=r"BcountClassOfSliceEq\(values, begin, l_2 \* 256 \+ begin, b_0\) ?@heapAfter_BucketPointers@@^classifier.countClassOfSliceEq\(values, begin, l_2 \* 256 \+ begin, b_0\)@@heapAfter_classify_locally"
MAIN="W"
KEEP=r"b_0|l_2|l_5|arr_12|quotient|begin|end|null|wellFormed|created|heapAfter|anon_heap|= bucket_starts$|bucket_pointers"
p=[PSN,"W",B,"A100","R10","A500",MAIN]
p+=scut("0", "b_0", "W")
p+=scut("b_0", "1 + b_0", "W")
p+=scut("1 + b_0", "result_num_buckets", "W")
p+=[MAIN,"SCLASS_AXIOM_OPTIONS_KEY=CLASS_AXIOM_OFF",
    r"HContract_axiom_for_countClassOfSliceEq_in_de_wiesler_Classifier@@countClassOfSliceEq\(values, begin, l_2 \* 256 \+ begin, b_0\) ?@heapAfter_classify_locally@@^classifier.countClassOfSliceEq",
    "A500", f"Z{KEEP}", r"HDefinition_axiom_for_bufferLen_in_de_wiesler_Buffers@@self.bufferLen\(b_0\) ?@heapAfter_classify_locally@@^self.bufferLen\(b_0\)", r"HDefinition_axiom_for_bufferLen_in_de_wiesler_Buffers@@self.bufferLen\(b_0\) ?@heapAfter_classify_locally@@^self.bufferLen\(b_0\)", r"HDefinition_axiom_for_bufferLen_in_de_wiesler_Buffers@@self.bufferLen\(b_0\) ?@heapAfter_classify_locally@@^self.bufferLen\(b_0\)", r"HDefinition_axiom_for_bufferLen_in_de_wiesler_Buffers@@self.bufferLen\(b_0\) ?@heapAfter_classify_locally@@^self.bufferLen\(b_0\)", "D3000","M3000","A3000","SSPLITTING_OPTIONS_KEY=SPLITTING_DELAYED","D3000","M3000","A5000","W"]
print(';;;'.join(p))
