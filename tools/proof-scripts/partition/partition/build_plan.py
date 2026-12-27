import sys
P2 = "SDEP_OPTIONS_KEY=DEP_ON;;;SNON_LIN_ARITH_OPTIONS_KEY=NON_LIN_ARITH_DEF_OPS;;;SSPLITTING_OPTIONS_KEY=SPLITTING_OFF;;;SQUANTIFIERS_OPTIONS_KEY=QUANTIFIERS_NON_SPLITTING;;;D3000;;;M3000;;;A20000;;;SSPLITTING_OPTIONS_KEY=SPLITTING_DELAYED;;;A20000"
P1 = "SDEP_OPTIONS_KEY=DEP_OFF;;;SNON_LIN_ARITH_OPTIONS_KEY=NON_LIN_ARITH_NONE;;;SSPLITTING_OPTIONS_KEY=SPLITTING_OFF;;;SQUANTIFIERS_OPTIONS_KEY=QUANTIFIERS_NON_SPLITTING;;;SNON_LIN_ARITH_OPTIONS_KEY=NON_LIN_ARITH_DEF_OPS;;;D3000;;;M3000;;;SNON_LIN_ARITH_OPTIONS_KEY=NON_LIN_ARITH_NONE;;;A20000;;;SSPLITTING_OPTIONS_KEY=SPLITTING_DELAYED;;;A20000"
PS = "SCLASS_AXIOM_OPTIONS_KEY=CLASS_AXIOM_OFF;;;SQUERYAXIOM_OPTIONS_KEY=QUERYAXIOM_OFF;;;SDEP_OPTIONS_KEY=DEP_ON;;;SNON_LIN_ARITH_OPTIONS_KEY=NON_LIN_ARITH_DEF_OPS;;;SSPLITTING_OPTIONS_KEY=SPLITTING_OFF;;;SQUANTIFIERS_OPTIONS_KEY=QUANTIFIERS_NON_SPLITTING;;;A5000"
PSN = "SCLASS_AXIOM_OPTIONS_KEY=CLASS_AXIOM_OFF;;;SQUERYAXIOM_OPTIONS_KEY=QUERYAXIOM_OFF;;;SDEP_OPTIONS_KEY=DEP_ON;;;SNON_LIN_ARITH_OPTIONS_KEY=NON_LIN_ARITH_DEF_OPS;;;SSPLITTING_OPTIONS_KEY=SPLITTING_OFF;;;SQUANTIFIERS_OPTIONS_KEY=QUANTIFIERS_NON_SPLITTING"
RESET = "W;;;SDEP_OPTIONS_KEY=DEP_OFF;;;SCLASS_AXIOM_OPTIONS_KEY=CLASS_AXIOM_DELAYED;;;SQUERYAXIOM_OPTIONS_KEY=QUERYAXIOM_ON;;;SNON_LIN_ARITH_OPTIONS_KEY=NON_LIN_ARITH_DEF_OPS;;;SSPLITTING_OPTIONS_KEY=SPLITTING_DELAYED;;;SQUANTIFIERS_OPTIONS_KEY=QUANTIFIERS_NON_SPLITTING_WITH_PROGS"
def seg(v, plan): return RESET + ";;;V" + v + ";;;" + plan + ";;;W"
segs = {}
segs['228319'] = P1
segs['200034,222393'] = P2
segs['44275'] = r"T^\\forall int bucket; \( bucket >= 0@@b_0;;;" + P2
segs['60072'] = "SCLASS_AXIOM_OPTIONS_KEY=CLASS_AXIOM_OFF;;;SQUERYAXIOM_OPTIONS_KEY=QUERYAXIOM_OFF;;;" + P2
G1 = r"HContract_axiom_for_initialReadAreasCount_in_de_wiesler_BucketPointers@@S:^self_0.initialReadAreasCount\(@@^self_0.initialReadAreasCount\("
G2 = r"HContract_axiom_for_initialReadAreasCountLemma_in_de_wiesler_BucketPointers@@S:^self_0.initialReadAreasCountLemma@@^self_0.initialReadAreasCountLemma"
G3 = r"HDefinition_axiom_for_isAtInitialState_in_de_wiesler_BucketPointers@@S:^self_0.isAtInitialState\(\)@@^self_0.isAtInitialState"
segs['30519'] = f"{PS};;;{G1};;;{G2};;;A5000;;;{G3};;;A300;;;Zb_0|isAtInitialBucketState;;;SSPLITTING_OPTIONS_KEY=SPLITTING_NORMAL;;;A3000"
B1 = r"HDefinition_axiom_for_bucketStart_in_de_wiesler_BucketPointers@@S:bucketStart\(self_0@@^de.wiesler.BucketPointers::bucketStart\(self_0"
B2 = r"HDefinition_axiom_for_blockAligned_in_de_wiesler_Buffers@@S:blockAligned@@^de.wiesler.Buffers::blockAligned"
segs['4601'] = PS + r";;;WbucketStart\(self_0|blockAligned;;;" + f"{B1};;;A200;;;{B2};;;{B2};;;A300;;;D3000;;;M3000;;;A5000;;;D3000;;;M3000;;;A5000"
H1 = r"HContract_axiom_for_initialReadAreasBlockClassified_in_de_wiesler_BucketPointers@@S:initialReadAreasBlockClassified@@^self_0.initialReadAreasBlockClassified"
H2 = r"HContract_axiom_for_initialReadAreasCountBucketElements_in_de_wiesler_BucketPointers@@S:initialReadAreasCountBucketElements\(@@^self_0.initialReadAreasCountBucketElements\("
H3 = r"HContract_axiom_for_initialReadAreasCountBucketElementsLemma_in_de_wiesler_BucketPointers@@S:initialReadAreasCountBucketElementsLemma@@^self_0.initialReadAreasCountBucketElementsLemma"
INIT = r"WisAtInitialState\(\)|b < self_0.num_buckets;;;" + G3 + ";;;Zb_0|isAtInitialBucketState|num_buckets;;;SSPLITTING_OPTIONS_KEY=SPLITTING_NORMAL;;;A3000;;;SSPLITTING_OPTIONS_KEY=SPLITTING_OFF"
MOD = r"WmoduloInt\(begin;;;D3000;;;M3000;;;A5000"
CLS = r"WisClassifiedBlock;;;HDefinition_axiom_for_isClassifiedBlocksRange_in_de_wiesler_Classifier@@S:^classifier.isClassifiedBlocksRange@@^classifier.isClassifiedBlocksRange;;;A20000"
CLS3 = open(__import__('os').path.join(__import__('os').path.dirname(__file__), 'cls3_frag.txt')).read()
segs['16508'] = f"{PS};;;R10;;;{H1};;;{H2};;;A3000;;;{H3};;;A3000;;;R10;;;{INIT};;;{MOD};;;{CLS};;;W;;;{PSN};;;{CLS3}"
I1 = "HimpLeft@@-> de.wiesler.Partition.bucketCountsToTotalCount"
D1 = "HDefinition_axiom_for_bucketCountsToTotalCount_in_de_wiesler_Partition@@^de.wiesler.Partition.bucketCountsToTotalCount@@^de.wiesler.Partition.bucketCountsToTotalCount"
V1 = "HDefinition_axiom_for_isValidBucketStarts_in_de_wiesler_Functions@@S:^de.wiesler.Functions.isValidBucketStarts@@^de.wiesler.Functions.isValidBucketStarts"
segs['94500'] = PSN + f";;;{I1};;;WL:!bucketCountsToTotalCount;;;R10;;;{V1};;;A10000;;;WL:bucketCountsToTotalCount;;;{D1};;;W;;;A30;;;" + r"T^\\forall int bucket;.*Functions.countElement@@bucket_0;;;HimpLeft@@^0 <= bucket_0 & bucket_0 <= result_num_buckets;;;T^\\forall int element;.*moduloInt\(bsum@@element_0;;;HimpLeft@@^element_0 <= 2147483647 & -2147483648 <= element_0;;;A300;;;Zbsum\{int b;\}\(0|bucket_0|element_0|quotient|arr_|l_;;;A3000;;;D3000;;;M3000;;;A5000"
C1 = r"WelementsToReadOfBucketBlockClassified\(classifier;;;Tforall int b;.*elementsToReadOfBucketBlockClassified@@b_0;;;Zb_0;;;A1000"
C2 = r"WwrittenCountOfBucket\(b_0\)|isAtInitialBucketState\(b_0\)|nextWriteOf\(b_0\);;;Tforall int b;.*self_0.isAtInitialBucketState@@b_0;;;A50;;;HDefinition_axiom_for_isAtInitialBucketState_in_de_wiesler_BucketPointers@@^self_0.isAtInitialBucketState\(b_0\)@@^self_0.isAtInitialBucketState;;;Zb_0|null;;;A3000"
segs['176508'] = f"{PS};;;R10;;;{C1};;;{C2}"
FR = "Wo_0.f_0 = f_0_0;;;Zo_0|f_0;;;SSPLITTING_OPTIONS_KEY=SPLITTING_NORMAL;;;A3000;;;SSPLITTING_OPTIONS_KEY=SPLITTING_OFF"
AB = r"WallBucketsClassified\(values|isClassOfSlice\(values;;;HDefinition_axiom_for_allBucketsClassified_in_de_wiesler_Partition@@S:allBucketsClassified@@^de.wiesler.Partition.allBucketsClassified;;;A100;;;T^\\forall int b;.*isClassOfSlice\(values.*smallBucketIsSorted@@%b_;;;A3000"
SB = r"WsmallBucketsInRangeSorted\(values|smallBucketIsSorted\(values;;;HDefinition_axiom_for_smallBucketsInRangeSorted_in_de_wiesler_Sorter@@S:smallBucketsInRangeSorted@@^de.wiesler.Sorter.smallBucketsInRangeSorted;;;A100;;;T^\\forall int b;.*isClassOfSlice\(values.*smallBucketIsSorted@@%b_;;;A3000"
SB2 = r"WsmallBucketIsSorted;;;HDefinition_axiom_for_smallBucketIsSorted_in_de_wiesler_Sorter@@S:smallBucketIsSorted@@^de.wiesler.Sorter.smallBucketIsSorted;;;W!seqPerm|isClassOfSlice;;;A100"
AB2 = r"WisClassOfSlice\(values;;;HDefinition_axiom_for_isClassOfSlice_in_de_wiesler_Classifier@@S:isClassOfSlice\(values@@^classifier.isClassOfSlice;;;W!seqPerm;;;A100;;;T^\\forall int b; \( \\forall int i;@@b_0;;;A50;;;T^\\forall int i;.*classOf\(values\[i\]@heapAfter_cleanup@@%i_;;;A3000"
SPC = r"WseqPerm;;;HseqPermCountsInt@@S:^seqPerm@@^seqPerm;;;W;;;A300"
segs['144910'] = f"{PS};;;R10;;;A3000;;;R10;;;A3000;;;W;;;{PSN};;;{FR};;;{AB};;;{SB};;;W;;;{PSN};;;{SB2};;;{AB2};;;W;;;{PSN};;;{SPC}"
order = sys.argv[1].split(',') if len(sys.argv) > 1 else ['228319','200034,222393','44275','60072','30519','4601','16508','94500','176508','144910']
keys = {k: k for k in segs}; keys.update({k.split(',')[0]: k for k in segs})
out = ";;;".join(seg(keys[o], segs[keys[o]]) for o in order) + ";;;V;;;W"
sys.stdout.write(out)
