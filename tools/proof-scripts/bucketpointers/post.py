import sys; sys.path.insert(0,'/home/tmp/claude-5720/s/220923667373/scratchpad/bp2')
from drv import R,status
H='store(heap, final<int[]>(self, de.wiesler.BucketPointers::#buffer), arr(moduloInt(1 + moduloInt(bucket * 2))), moduloInt(256 + self.nextWriteOf(bucket)))'
def dep(m): return 'dependency on="de.wiesler.BucketPointers::%s(heapAfter_Increment, self, bucket)" heap="%s";\n'%(m,H)
def post(r, log=print):
    for g,s in r.goals():
        f=s[s.find('self = null, ')+13:]
        sc=None
        for m in ['nextWriteOf','remainingWriteCountOfBucket','writtenCountOfBucket','lastReadOf']:
            if f.count('self.%s(bucket)'%m)>=1 and '@heapAfter' in f and 'toReadCount' not in f and f.count('heapAfter')==1:
                sc=dep(m)+'auto steps=20000;'
        if sc is None and 'toReadCountOfBucket(bucket) @heapAfter' in f:
            sc='rule ifthenelse_split;'
        if sc is None: sc='auto steps=20000;'
        log(g, f[:60], status(r.script(sc,g)))
if __name__=='__main__':
    r=R(sys.argv[1]); post(r)
    for g,s in r.goals(): print(g, s[s.find('self = null, ')+13:][:300])
