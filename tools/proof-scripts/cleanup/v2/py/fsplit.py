import re
def fsplit(side):
    side=' '.join(side.split()).replace('java.lang.Object,Field','java.lang.Object\x01Field')
    out=[]; d=0; cur=''
    for ch in side:
        if ch in '([{': d+=1
        elif ch in ')]}': d-=1
        if ch==',' and d==0:
            out.append(cur.strip()); cur=''
        else: cur+=ch
    if cur.strip(): out.append(cur.strip())
    return [o.replace('\x01',',') for o in out]
def seq(p,g):
    s=p.show(g); a,b=s.split('==>',1)
    return fsplit(a), fsplit(b)
def grepseq(p,g,rx,neg=None,side='L',n=400):
    A,B=seq(p,g)
    for f in (A if side=='L' else B):
        if re.search(rx,f) and not (neg and re.search(neg,f)): print('>>',f[:n])
