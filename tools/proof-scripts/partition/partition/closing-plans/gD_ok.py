import sys; sys.path.insert(0, __file__.rsplit('/',1)[0]); from common import *
st = [PSN, "A300",
 r"T^\\forall int element;.*self.countElement\(element\) @heapAfter_classify_locally@@element_0",
 r"T^\\forall int element;.*self.countElement\(element\) ?@heapAfter_permute@@element_0",
 r"T^\\forall int element;.*writtenElementsCountElement.*= self_0.elementsToReadCountElement@@element_0",
 r"HDefinition_axiom_for_initialReadAreasCount_in_de_wiesler_BucketPointers@@self_0.initialReadAreasCount\(values, begin, end\) @heapAfter_BucketPointers@@^self_0.initialReadAreasCount",
 r"T^\\forall int element;.*first_empty_position@@element_0",
 r"Bfirst_empty_position.*element_0@@^de.wiesler.Functions.countElement\(values, begin, .*element_0\) @heapAfter_BucketPointers$@@heapAfter_classify_locally",
 r"Bself.countElement\(element_0\) ?@heapAfter_permute@@^self.countElement\(element_0\) ?@heapAfter_permute$@@heapAfter_classify_locally",
 r"Bde.wiesler.Functions.countElement\(values, begin, end, element_0\) @heapAfter_Buffers@@^de.wiesler.Functions.countElement\(values, begin, end, element_0\) @heapAfter_Buffers$@@.",
 r"HContract_axiom_for_countElement_in_de_wiesler_Functions@@S:countElement\(values, begin, end, element_0\) @heapAfter_cleanup =@@^de.wiesler.Functions.countElement\(values, begin, end, element_0\) @heapAfter_cleanup$",
 r"HContract_axiom_for_countElement_in_de_wiesler_Functions@@S:countElement\(values, begin, end, element_0\) @heapAfter_cleanup =@@^de.wiesler.Functions.countElement\(values, begin, end, element_0\)$",
 "A3000", "D3000", "M3000", "A10000",
]
sys.stdout.write(out([seg("230931", st)]))
