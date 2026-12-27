import re,sys,os,glob
d,out,pfx=sys.argv[1],sys.argv[2],sys.argv[3]
m=open(out,'w'); miss=[]
for f in sorted(glob.glob(d+'/g*.txt')):
    t=open(f).read(); a=t.split('\n==>')[0]
    sub=set(re.findall(r'^ ([\w.]+)\.\* \\subset freshLocs\(heap\),?$',a,re.M))
    cr=set(re.findall(r'^ ([\w.]+)\.\$created = TRUE,?$',a,re.M))
    xs=sorted(sub&cr)
    ser=os.path.basename(f)[1:-4]
    if not xs: miss.append(ser); continue
    x=xs[0]; xt=('final<int[]>(self, de.wiesler.Storage::#%s)'%x[5:]) if x.startswith('self.') else x; E='elementOf<Loc>(pair<Object,Field>(%s, java.lang.Object::#$created), freshLocs(heap))'%xt
    p='%s_%s.kps'%(pfx,x.replace('.','_'))
    open(p,'w').write('cut "!%s";\nrule notLeft formula="!%s";\nrule allFieldsSubsetOf formula="%s";\nrule closeTrue;\n'%(E,E,E))
    m.write('%s %s\n'%(ser,os.path.abspath(p)))
print('missing',miss)
