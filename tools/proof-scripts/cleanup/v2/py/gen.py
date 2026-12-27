from hd import *
import k
def gen(p,g,steps=4000):
    """generic attempts: SIMPLE keep + inline demod"""
    ok=keepauto(p,g,keepL=SIMPLE,steps=steps,inline=True)
    if ok: return True
    return keepauto2(p,g,keepL=SIMPLE2,steps=steps)
