import sys; sys.path.insert(0, __file__.rsplit('/',1)[0]); from common import *
S90 = r"S:^bsum\{int iv;\}\(0, begin \* -1 \+ end, \\if \( \\if \( iv >= 0 & iv <= -1 \+ begin \* -1 \+ end\) \\then \((select<any>\(heapAfter_cleanup|values\[ ?begin \+ iv\]@heapAfter_cleanup)"
EB = "Hequal_bsum5@@" + S90
X = "(int)element_0"
GC = r"bsum{int iv;}(0, end - begin, \if (\if (iv >= 0 & iv <= -1 + end - begin) \then (select<any>(heapAfter_cleanup, values, arr(begin + iv))) \else (seqGetOutside) = " + X + r") \then (1) \else (0))"
GH = r"bsum{int iv;}(0, end - begin, \if (\if (iv >= 0 & iv <= -1 + end - begin) \then (select<any>(heap, values, arr(begin + iv))) \else (seqGetOutside) = " + X + r") \then (1) \else (0))"
PC = r"bsum{int i;}(begin, end, \if (select<int>(heapAfter_cleanup, values, arr(i)) = " + X + r") \then (1) \else (0))"
PH = r"bsum{int i;}(begin, end, \if (select<int>(heap, values, arr(i)) = " + X + r") \then (1) \else (0))"
SPN = "SSPLITTING_OPTIONS_KEY=SPLITTING_NORMAL"; SPO = "SSPLITTING_OPTIONS_KEY=SPLITTING_OFF"
NI = r"Winstance<int>\(element_0\) = TRUE"
st = [PSN,
 "K!3000@@wellFormed(heapAfter_cleanup)",
 r"Z^bsum\{int iv;\}\(0, begin \* -1 \+ end, \\if \( \\if \( iv >= 0 & iv <= -1 \+ begin \* -1 \+ end\) \\then \(select<any>|\\forall int element;|wellFormed|^begin|^end|^values.length|values = null",
 "J1@@instance<int>(element_0) = TRUE",
 # not-instance case
 NI, EB, SPN, "A2000",
 NI, r"HapplyEq@@S:^instance<int>\(element_0\) = TRUE$@@^element_0$",
 NI, r"HapplyEqReverse@@S:^instance<int>\(element_0\) = TRUE$@@^element_0$",
 NI, "A2000", SPO,
 # instance case
 r"WL:instance<int>\(element_0\)",
 "Hcast" "Add@@" + S90 + "@@^element_0$", "Hcast" "Add@@" + S90 + "@@^element_0$",
 "J1@@inInt(" + X + ")",
 r"WinRangeInt\(cast<int>\(element_0\)\)", EB, SPN, "A3000", SPO,
 r"WA:cast<int>\(element_0\)",
 r"T^\\forall int element;.*bsum\{int i;\}\(begin, end, \\if \( values\[i\]@heapAfter_cleanup = element\)@@" + X,
 "J1@@" + GC + " = " + PC,
 "J1@@" + GH + " = " + PH,
 r"Hequal_bsum5@@S:^bsum\{int iv;\}\(0, end - begin", "A3000",
 r"HapplyEq@@S:^bsum\{int iv;\}\(0, begin \* -1 \+ end, .* = bsum\{int i;\}\(begin, end@@^bsum\{int iv;\}", "A500",
]
sys.stdout.write(out([seg("264547", st)]))
