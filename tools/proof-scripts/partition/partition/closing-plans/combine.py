import sys, subprocess, os
sys.path.insert(0, os.path.dirname(__file__)); from common import *
D = os.path.dirname(__file__)
def segof(f):
    s = subprocess.check_output([sys.executable, os.path.join(D, f)]).decode()
    assert s.endswith(";;;V;;;W"); return s[:-len(";;;V;;;W")]
import gC, gC6
segs = [segof("gD_ok.py"), segof("gA_ok.py"), segof("gE1_ok.py"), segof("gE2_ok.py"), segof("gB_ok.py"),
        seg("304776", gC.st + gC6.st6)]
sys.stdout.write(out(segs))
