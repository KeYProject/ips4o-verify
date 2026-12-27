import re
def _split(side):
    return [' '.join(x.split()) for x in re.split(r',\n (?=\S)', side) if x.strip()]
def golist(p, fn, gs=None):
    gs=gs or [g for g,_ in p.goals()]
    out=open(fn,'w')
    for g in gs:
        r=p.r.raw('PATH %d\n'%g)[0]
        labs=[l.strip() for l in re.findall(r'\[\d+\] ([^/]*)', r)]
        labs=[l[:22] for l in labs if not l.startswith('CUT') and not l.startswith('Normal Execution') ]
        s=p.show(g); a,b=s.split('==>',1)
        B=[f for f in _split(b) if not re.match(r'^[\w.\[\]]+ = [\w.\[\]]+$', f)]
        out.write('%d | %s\n    ==> %s\n'%(g, '/'.join(x.replace('Usage','U').replace('Validity','V') for x in labs), ' ;; '.join(f[:300] for f in B)))
    out.close()
