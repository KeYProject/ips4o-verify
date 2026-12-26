import re,sys
W='/home/tmp/claude-5720/s/220923667373/scratchpad/wtBX/'
grp={}; g=0
for l in open(W+'contract-order.txt'):
    l=l.strip()
    if not l: g+=1; continue
    if l.startswith('#'): continue
    grp[l]=g
def find(cls,meth,kind):
    r=[(k,v) for k,v in grp.items() if k.startswith('de.wiesler.%s[de.wiesler.%s::%s('%(cls,cls,meth)) and kind in k]
    return r
for f in sys.argv[1:]:
    t=open(f).read()
    name=re.search(r'name=([^\n"]*)',t)
    own=re.search(r'"name" : "([^"]*)"',t) or re.search(r'contract=([^\n]*)',t)
    po=re.search(r'\\proofObligation\s*"?#?([^\n]*)',t)
    pn=re.search(r'"contract" : "([^"]*)"',t)
    own=pn.group(1) if pn else None
    og=grp.get(own)
    used=set()
    for c,m in re.findall(r'Contract_axiom_for_(\w+)_in_de_wiesler_(\w+)',t):
        for k,v in find(m,c,'operation contract'): used.add((k,v))
    for k in re.findall(r'contract=([^\)"]+?JML[^\)"]*?\.\d)',t):
        k=k.strip(); used.add((k,grp.get(k)))
    bad=[(k,v) for k,v in used if v is None or og is None or v>=og]
    print('==',own,'group',og)
    for k,v in sorted(bad,key=lambda x:str(x)): print('   LATER/UNKNOWN', v, k[:150])
