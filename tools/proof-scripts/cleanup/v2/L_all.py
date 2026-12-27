exec(open('L_a.py').read())
g=p.g()
p.st('oss;', g)
p.rep('rule andRight;')
gs=sorted(x for x,_ in p.goals())
gB=[x for x,t in p.goals() if 'isClassOfSlice(values, start, stop' in t.split('==>')[1]][0]
gC=[x for x,t in p.goals() if 'forall int element' in t.split('==>')[1]][0]
exec(open('L_b2.py').read())
h=partB(gB); partB2(h)
exec(open('L_c.py').read())
partC(gC)
print('ALLOPEN', p.goals())
p.save('/home/tmp/claude-5720/s/220923667373/scratchpad/wjE-tmp/n/Lall.proof')
