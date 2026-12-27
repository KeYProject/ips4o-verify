import re as _re
SST=r"HDefinition_axiom_for_isSortedSliceTransitive_in_de_wiesler_Functions@@isSortedSliceTransitive\(bucket_starts@@^de.wiesler.Functions.isSortedSliceTransitive"
SHOWK=r"bucket_starts|b_0|result_num_buckets|isSortedSliceTransitive|^begin|^end"
BS=lambda i: f"bucket_starts[{i}]@heapAfter_classify_locally"
def scut(i, j, back):
    """cut BS(i) <= BS(j), prove via isSortedSliceTransitive def; afterwards set selector `back`"""
    f=f"{BS(i)} <= {BS(j)}"
    ie=_re.escape(i)
    return [f"J0@@{f}", "W"+_re.escape(f), SST, r"WL:bucket_starts\[i\]@heapAfter_classify_locally", f"Z{SHOWK}", "A20",
            r"T^\\forall int i;.*bucket_starts\[i\]@heapAfter_classify_locally@@"+i,
            r"HimpLeft@@-> \\forall int j;.*bucket_starts\["+ie+r"\]@heapAfter_classify_locally <= bucket_starts\[j\]",
            r"T^\\forall int j;.*bucket_starts\["+ie+r"\]@heapAfter_classify_locally <= bucket_starts\[j\]@@"+j,
            "SSPLITTING_OPTIONS_KEY=SPLITTING_NORMAL", "A3000", "SSPLITTING_OPTIONS_KEY=SPLITTING_OFF", back]
