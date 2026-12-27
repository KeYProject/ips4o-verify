import re,sys
def cuts(fs, keep, auto=3000):
    out=[]
    for f,rx in fs:
        out += [f"J0@@{f}", f"W{rx}", f"Z{keep}", f"A500", f"D3000", f"M3000", f"A{auto}", "W"]
    return out
