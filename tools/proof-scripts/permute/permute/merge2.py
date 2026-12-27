#!/usr/bin/env python3
"""merge.py base.proof out.proof w1.proof w2.proof ...
For each open goal of base (by branch path), take the subtree from the first worker whose subtree at that path is closed (no opengoal)."""
import sys
sys.setrecursionlimit(100000)
def tokenize(s, start):
    i=start; n=len(s)
    while i<n:
        c=s[i]
        if c=='(' or c==')': yield (c,i,i+1); i+=1
        elif c=='"':
            j=i+1
            while True:
                if s[j]=='\\': j+=2; continue
                if s[j]=='"': break
                j+=1
            yield ('s',i,j+1); i=j+1
        elif c.isspace(): i+=1
        else:
            j=i
            while j<n and not s[j].isspace() and s[j] not in '()"': j+=1
            yield ('a',i,j); i=j
def parse(s):
    k=s.index('\n\\proof {')+len('\n\\proof {')
    root={'start':k,'kids':[],'head':'ROOT'}
    stack=[root]
    for t,a,b in tokenize(s,k):
        if t=='(':
            stack.append({'start':a,'kids':[],'head':None})
        elif t==')':
            node=stack.pop(); node['end']=b
            stack[-1]['kids'].append(node)
        elif t=='a' and s[a:b]=='}' and len(stack)==1: break
        else:
            if stack[-1]['head'] is None: stack[-1]['head']=s[a:b]
    return root
def branches(node): return [k for k in node['kids'] if k['head']=='branch']
def is_open(node):
    if node['head']=='opengoal': return True
    return any(is_open(k) for k in node['kids'])
def find_open(node, path, out):
    if node['head']=='opengoal': out.append(tuple(path)); return
    bi=0
    for k in node['kids']:
        if k['head']=='branch':
            find_open(k, path+[bi], out); bi+=1
        elif k['head']=='opengoal': out.append(tuple(path))
def at(node, path):
    for i in path:
        bs=branches(node)
        if i>=len(bs): return None
        node=bs[i]
    return node
def main():
    base=open(sys.argv[1]).read(); out=sys.argv[2]
    B=parse(base)
    prf=[k for k in B['kids'] if k['head']=='branch'][0]
    opens=[]; find_open(prf, [], opens)
    print('base open', len(opens))
    W=[]
    for w in sys.argv[3:]:
        s=open(w).read(); r=parse(s); W.append((w,s,[k for k in r['kids'] if k['head']=='branch'][0]))
    repl=[]; total=0
    for p in opens:
        bn=at(prf,p)
        best=None; bn=at(prf,p); bt=base[bn['start']:bn['end']]
        for (w,s,wp) in W:
            wn=at(wp,p)
            if wn is None: continue
            t=s[wn['start']:wn['end']]
            if ' '.join(t.split())==' '.join(bt.split()): continue
            cnt=[]; find_open(wn,[],cnt)
            if best is None or len(cnt)<best[2]: best=(s,wn,len(cnt))
        if best and best[2]==0:
            s,wn,no=best; total+=no-1
            repl.append((bn['start'],bn['end'],s[wn['start']:wn['end']]))
    repl.sort()
    res=[]; pos=0
    for a,b,txt in repl:
        res.append(base[pos:a]); res.append(txt); pos=b
    res.append(base[pos:])
    import re
    open(out,'w').write(re.sub(r'\\javaSource "[^"]*"', lambda m:'\\javaSource "/home/tmp/claude-5720/s/220923667373/scratchpad/w6-permute/src/main/java"', ''.join(res), count=1))
    print('replaced', len(repl), 'remaining open', len(opens)+total)
main()
