# Sorter partial proofs (JavaCard:off, javaSemantics)

`\javaSource` is relative (`../../../../src/main/java`); `gunzip -k` before `key-cli replay`.

| file | contract | open goals |
|---|---|---|
| `sample_sort-35open.proof.gz` | `Sorter::sample_sort` | 35 (DiffReplay port of the old proof + `AUTO=30000`) |
| `partition-31open.proof.gz` | `Sorter::partition` | 31 (DiffReplay port; the 279 goals below the two block-validity nodes "valuesBeforePartition == before_from_sorted_samples / invariant_for(classifier)" and "seqPerm / classOf(split0) != classOf(split1) / exists" and the 18 seqPerm goals of the `before_from_sorted_samples == before_copy_unique` block were pruned back to those three block-validity nodes) |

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

Lessons (apply to the two open proofs):
- These proofs carry `SPLITTING_OFF` and `NON_LIN_ARITH_NONE` in their header: auto never splits a succedent
  conjunction and never expands `moduloInt`. Set `SPLITTING_DELAYED` / `NON_LIN_ARITH_DEF_OPS` explicitly.
- `arrayLengthIsAnInt`/`arrayLengthNotNegative` loop forever on small hidden goals: remove them (`N`).
- Goals `seqCount(S1,e) = seqCount(S2,e)` where the antecedent has the chain but the `seqDef`s differ only in the
  bound variable object: op `L` (applyEq matches modulo renaming, auto then closes). `seqPerm(S@h', S)` with
  `h' = h[anon({}, ...)]`: op `o`.
- MODFIX/DIVFIX and `K` cuts fail on full sequents: hide first (`Z`), with `NON_LIN_ARITH_DEF_OPS`.

New Drv13 ops (driver/Drv13.java): `O<n>` unify equal-printing binder terms, `o<n>` unify the differing pair of
a succedent goal, `L` equation chain, `a<n>` auto re-enabling goals, `q<regex>` term-difference diagnostics.

Next steps:
- sample_sort: run `L, A3000, o3000, A3000, SSPLITTING_OPTIONS_KEY=SPLITTING_DELAYED,
  NarrayLengthIsAnInt+arrayLengthNotNegative, A10000` (was started, not finished), then work the remaining goals
  (loop-invariant preservation / Pre+Post of `sample_sort_recurse_on`, the `sortednessFromPartitionSorted` block, final post).
- partition: plain auto with splitting on the two pruned block goals case-splits on `classOf` values (91 open):
  use main's hints instead (`tools/proof-hints/key/...Sorter__partition...`): instantiate the copy_unique postcondition
  at 0 and 1, `Use Dependency Contract` of `Classifier::classOf` between `heapAfter_from_sorted_samples` and
  `heapAfter_PartitionResult`, Classifier `<inv>` dependency contract. The `Pre (copy_unique)` goal must establish the new
  `(\bigint) begin + (\bigint) count * step - 1 < end` (from `(\bigint) step * num_buckets - 1 <= num_samples`).
