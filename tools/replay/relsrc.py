import sys,os,re
W=sys.argv[1]; P=W+'/src/main/'
n=0
for root,_,fs in os.walk(W+'/src/main'):
    for f in fs:
        if not f.endswith('.proof'): continue
        p=os.path.join(root,f)
        with open(p,'rb') as fh: head=fh.read(20000)
        m=re.search(rb'\\javaSource "(/[^"]*)";',head)
        if not m: continue
        tgt=m.group(1).decode()
        rel=os.path.relpath(P+tgt.split('/src/main/',1)[1], root)
        data=open(p,'rb').read().replace(m.group(0), ('\\javaSource "%s";'%rel).encode(),1)
        open(p,'wb').write(data); n+=1
print('relativized',n)
