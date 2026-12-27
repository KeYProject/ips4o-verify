import subprocess,os,sys
from concurrent.futures import ThreadPoolExecutor
R='/home/tmp/claude-5720/s/220923667373/scratchpad/wtBP2'
fs=[l.rstrip('\n') for l in open(sys.argv[1]) if l.strip()]
N=int(sys.argv[2]) if len(sys.argv)>2 else 6
def run(p):
    try:
        r=subprocess.run(['java','-Xmx6g','-Dlogback.configurationFile='+R+'/gradle/disablelogging.xml','-Djava.io.tmpdir=/home/tmp/claude-5720/s/220923667373/scratchpad/jtmp','-Dkey.contractOrder='+R+'/contract-order.txt','-jar',R+'/tools/key-cli-3.1.0-dev.jar','replay',p],capture_output=True,text=True,timeout=1200,cwd=R)
        l=(r.stdout.strip().splitlines() or ['none'])[-1]
    except Exception: l='REPLAY timeout'
    print(l[:60]+' | '+p,flush=True)
with ThreadPoolExecutor(N) as ex: list(ex.map(run,fs))
