from lem import *
def C(a,b,sk): return 'de.wiesler.Functions.countElement(values, %s, %s, %s)'%(a,b,sk)
def partC(g):
    p.r.raw('STRAT QUERYAXIOM_OPTIONS_KEY QUERYAXIOM_OFF\n')
    O={x for x,_ in p.goals()}-{g}
    p.st('rule allRight;',g); g=nx(p,O)[0]
    p.st('rule impRight;',g); g=nx(p,O)[0]
    sk=re.search(r'\b(element_\d+)\b', p.show(g).split('==>')[1]).group(1)
    g=lemcut(p,g,'de.wiesler.Functions.countElementSplit(values, start, head_stop, stop)','Functions')
    g=lemcut(p,g,'de.wiesler.Functions.countElementSplit(values, head_stop, tail_start, stop)','Functions')
    for rx in [r'countElement\(values, start, stop, element\)', r'countElement\(values, head_stop, stop, element\)']:
        p.inst('allLeft','L',rx,{'t':sk},g=g); g=nx(p,O)[0]
    for a,b in [('start','stop'),('start','head_stop'),('head_stop','tail_start'),('tail_start','stop')]:
        p.appat('Contract_axiom_for_countElement_in_de_wiesler_Functions','R','.*',r'de\.wiesler\.Functions\.countElement\(values, %s, %s, %s\)'%(a,b,sk),g=g)
        g=nx(p,O)[0]
    p.hide('L', r'^\\forall', g=g); g=nx(p,O)[0]
    a,b,c,d,e=C('start','stop',sk),C('start','head_stop',sk),C('head_stop','tail_start',sk),C('tail_start','stop',sk),C('head_stop','stop',sk)
    facts=['%s = %s + %s'%(a,b,e), '%s = %s + %s'%(e,c,d), '%s >= 0'%b, '%s >= 0'%c, '%s >= 0'%d, '%s <= stop - start'%a, 'stop - start <= 2147483647',
           'addJint(%s, %s) = %s + %s'%(b,d,b,d), 'addJint(%s, %s + %s) = %s + (%s + %s)'%(c,b,d,c,b,d)]
    g,ok=trycut4(p,g,'subJint(stop, start) = stop - start'); assert ok
    print(p.r.raw('NOTACLET Definition_axiom_for_countElement_in_de_wiesler_Functions\n'))
    for f in facts:
        sh,use=cutshow(p,g,f)
        O2={x for x,_ in p.goals()}-{sh}
        p.r.raw('HIDE %s L .*(isClassOfSlice|\\\\forall|bsum).*\n'%sh); s=nx(p,O2)[0]
        if f.startswith('addJint'):
            print(p.r.raw('HIDE %s L .*(->|&|\\||addJint|subJint|moduloInt|quotient|inRangeInt|created|wellFormed).*\n'%s)[:2]); s=nx(p,O2)[0]
        p.r.raw('HIDE %s R ^(?!\\s*(%s|values = null)).*\n'%(s, re.escape(' '.join(f.split())[:40]))); s=nx(p,O2)[0]
        if f.startswith('addJint'):
            p.r.raw('HIDE %s R ^(?!\\s*%s).*\n'%(s, re.escape(' '.join(f.split())[:40]))); s=nx(p,O2)[0]
        p.safeauto(s, 6000)
        if nx(p,O2): print('FACT OPEN', f, nx(p,O2)); return
        print('FACT ok', f[:80])
        g=use
    p.safeauto(g, 3000)
    print('PARTC', nx(p,O))
