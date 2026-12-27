import sys; sys.path.insert(0, __file__.rsplit('/',1)[0]); from common import *
st = [PSN,
 r"T^\\forall int i;.*classOf\(values\[i\]@heapAfter_cleanup\) @heapAfter_cleanup = b_0@@i_0",
 "A3000",
]
sys.stdout.write(out([seg("277102", st)]))
