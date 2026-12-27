# Sorter proofs (JavaCard:off, javaSemantics)

All Sorter contracts are closed. Recipes, for reuse on other proofs. `sample_sort`: see `sample_sort/README.md`.

`Sorter::sample` closed (in `src/main/key/Sorter`, `.proof.gz`). Recipe that closed it, starting from the
DiffReplay port (20 open), with `Drv13` (`PLANSEP=$'\n'`):

```
L                                   # eqchain: chain antecedent seqCount equations (matched modulo bound-variable renaming)
A3000
o3000                               # unify the differing seqDef pair of a succedent seqPerm/equation (cut x = y, auto, rewrite)
A3000
SNON_LIN_ARITH_OPTIONS_KEY=NON_LIN_ARITH_DEF_OPS
WmoduloInt\(begin \+ self\.num_samples\)
Z^(?!\\forall)(?!\\exists)(?!.*seq)(?!.*\\if)(?!.*anon)(?!.*heap)(?!.*storage).*$
M5000
A20000
# then (r12 -> r17):
SNON_LIN_ARITH_OPTIONS_KEY=NON_LIN_ARITH_NONE
Z^(self\.num_samples <= -1 \+ begin \* -1 \+ end|end <= 2147483392|values\.length >= end|begin >= 0|self\.num_samples >= 3|.*self\.num_samples <= 2147483392.*)$
SSPLITTING_OPTIONS_KEY=SPLITTING_DELAYED
NarrayLengthIsAnInt+arrayLengthNotNegative
A3000
```

Lessons:
- These proofs carry `SPLITTING_OFF` and `NON_LIN_ARITH_NONE` in their header: auto never splits a succedent
  conjunction and never expands `moduloInt`. Set `SPLITTING_DELAYED` / `NON_LIN_ARITH_DEF_OPS` explicitly.
- `arrayLengthIsAnInt`/`arrayLengthNotNegative` loop forever on small hidden goals: remove them (`N`).
- Goals `seqCount(S1,e) = seqCount(S2,e)` where the antecedent has the chain but the `seqDef`s differ only in the
  bound variable object: op `L` (applyEq matches modulo renaming, auto then closes). `seqPerm(S@h', S)` with
  `h' = h[anon({}, ...)]`: op `o`.
- MODFIX/DIVFIX and `K` cuts fail on full sequents: hide first (`Z`), with `NON_LIN_ARITH_DEF_OPS`.

New Drv13 ops (driver/Drv13.java): `O<n>` unify equal-printing binder terms, `o<n>` unify the differing pair of
a succedent goal, `L` equation chain, `a<n>` auto re-enabling goals, `q<regex>` term-difference diagnostics.

`Sorter::partition` closed (in `src/main/key/Sorter`, `.proof.gz`; no JML change). What closed it, starting from the 31-open port:
- Arithmetic and `Pre` goals: split all conjuncts (`andRight`), `D3000`, `A3000`, `A3000`. The leftovers needed the
  `Storage` class invariant axiom or one `allLeft` instance.
- Block-validity and final-post goals: prune back to the "Validity"/"Usage" node, hide the `result_partition_<n>` select
  formulas (they cause case splits), set `CLASS_AXIOM_OFF`, `SPLITTING_OFF`, `NON_LIN_ARITH_NONE`, run auto to the end of the
  symbolic execution, then split the conjuncts. Every conjunct is then a small goal. Afterwards set
  `SPLITTING_DELAYED` and `NON_LIN_ARITH_DEF_OPS` again.
- Per conjunct: `Contract_axiom_for_<lemma>_in_de_wiesler_Sorter` for the `*Lemma` asserts, `Definition_axiom_*` on the
  antecedent lemmas for the final post, dependency contract of `classOf` for `split0`/`split1`, `applyEqReverse` or
  `seqPermTrans` for `seqPerm`, and `exists` instances taken from the skolems (`j_0 - begin`).
- Frame condition: apply `Class_invariant_axiom_for_de_wiesler_Storage` first (gives the non-null facts), hide everything
  except the heap equations, bounds and disjointness, then auto.
- Merge workers with `cleanup/merge.py`. If a worker pruned above an open goal of the base, prune the base to the same node
  first, otherwise that branch is skipped or merged at the wrong place.
