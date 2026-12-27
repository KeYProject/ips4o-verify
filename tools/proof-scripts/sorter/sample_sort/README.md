# Sorter::sample_sort (closed)

`base-8open.proof.gz` is the old 35-open partial (977k nodes) pruned back to 8 region heads (block 1, fallback post,
loop Pre/Post, tail Pre/Post, sortedness block, final post), header changed to CLASS_AXIOM_OFF, SPLITTING_DELAYED,
QUERYAXIOM_OFF. `all.py` closes them in about 3 minutes; the result is the installed proof.

- `Repl5.java`: `../../permute/swap_block/Repl5-forms.java` + `RWEQ <goal> ||| <eqRegex>` (rewrite with one antecedent
  equation everywhere; needs `Drv13` on the classpath). `rs.sh` starts it, `k.py` is the Python client, `h.py` the helpers,
  `s8.py` one function per region. The scratch paths and the node numbers in `all.py` need adapting.
- Recipe per region: `macro "symbex"`, `macro "simp-upd"`, rewrite every modulo/quotient term to its plain value
  (`eqrw`/`rwall`/`nbfacts`, 2 <= num_buckets <= 512 from `isValidBucketStarts`), split all conjuncts, then close each one with
  only the relevant formulas kept. Model methods: dependency contract with only frame facts kept (`depcl`), never the
  expanded storage invariant (it splits into > 100 goals).
- Pruning a closed subtree does nothing, and `SEL` of a missing goal falls through to another goal: check the goal exists.
