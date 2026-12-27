import sys
d='/home/tmp/claude-5720/s/220923667373/scratchpad/tree/'
c=[l.strip() for l in open(d+'tsl_cuts.txt') if l.strip()]
tail=open(d+sys.argv[2]).read() if len(sys.argv)>2 else ''
open(d+sys.argv[1],'w').write(''.join('cut "%s";\n'%x for x in c)+'auto steps=300000;\n'+tail)
