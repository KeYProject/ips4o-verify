# lemma part A: setup + clean facts. leaves single goal
from lem import *
p.r.raw('STRAT CLASS_AXIOM_OPTIONS_KEY CLASS_AXIOM_OFF\n')
p.st('macro "nosplit-prop";')
g=p.g()
for f in ['len = head_stop - start + (stop - tail_start)', 'addJint(offset, len) = offset + len', 'subJint(head_stop, start) = head_stop - start', 'subJint(stop, tail_start) = stop - tail_start', 'addJint(offset, subJint(head_stop, start)) = offset + (head_stop - start)']:
    g,ok=trycut4(p,g,f); assert ok
g,l=copyfact(p,g,'\\forall int i; (start <= i & i < head_stop -> values[i] = buffer[offset + (i - start)])', r'values\[addJint\(start, i\)\]', 'I - start', ['addJint(start, I - start) = I', 'addJint(offset, I - start) = offset + (I - start)'])
assert not l
g,l=copyfact(p,g,'\\forall int i; (tail_start <= i & i < stop -> values[i] = buffer[offset + (head_stop - start) + (i - tail_start)])', r'values\[addJint\(tail_start, i\)\]', 'I - tail_start', ['addJint(tail_start, I - tail_start) = I', 'addJint(offset + (head_stop - start), I - tail_start) = offset + (head_stop - start) + (I - tail_start)'])
assert not l
p.save('/home/tmp/claude-5720/s/220923667373/scratchpad/wjE-tmp/n/LA.proof')
print('PART A DONE', g)
