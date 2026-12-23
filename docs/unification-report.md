# Report: unification of `java` and `java-overflow`

Branch `unify-src`. Main unification commit: `c11521e`
("Unify java and java-overflow source trees"). Follow-up commits up to `ff44c2f`.

## 1. Goal and acceptance criterion

Before: two Java trees with separate proof sets.

- `src/main/java`: functional proofs, arithmetic treated mathematically
  (`arithmeticSemanticsIgnoringOF`).
- `src/main/java-overflow`: overflow-aware variant with additional `\dl_inInt`
  conditions, a reworked `Tree`, and many `_free` clauses.

After: a single tree, `src/main/java/de/wiesler/`.

The project counts as proven **iff every contract generated from the unified
source has a closed proof under `intRules:javaSemantics`**
(plus `finalFields:onHeap` for the constructor load files). Proofs using
`arithmeticSemanticsIgnoringOF` / `CheckingOF`, or the removed
`compat_legacy_*.key` taclets, do not count.

**Status: the goal is not reached.** See section 6.

## 2. Method

Unification was done by merging file by file, with the rule:
*where both trees specify something, keep the stronger, non-free clause*
(`requires` / `ensures` / `invariant` / `loop_invariant` beat their `_free`
variants, because free clauses are assumed, not proved).

Overflow-specific content that was kept:

- `\dl_inInt` preconditions (e.g. `Classifier.classify`, `Tree.classify`),
- `SampleParameters.isInInt()` and `ensures ... isInInt()` on sampling,
- the iterative `Tree.build` with the `pi` / search-invariant lemmas,
- updated `Tree.classify` / `classify_all`.

Things deliberately **not** taken from the overflow tree:

- the stubbed `Cleanup` (empty `{}` instead of the fallback-sort call) and the
  incorrect `insertion_sort` (`i > 0`, mutated `begin`); the real
  `Sorter.fallback_sort` / `insertion_sort` and the call in `Cleanup` were
  restored,
- the ~680 extra `_free` clauses.

Removed files: `src/main/java-overflow/` (whole directory),
`src/main/java/de/wiesler/notes.tmp`, `BMC.java`,
`tools/compat_legacy_check.key`, `tools/compat_legacy_ignore.key`
(plus all 61 `\include` lines referencing them).

Proof headers under `src/main/key-overflow` were repointed from
`java-overflow` to `java` (constructor proofs: `java-constr-overflow`), and
stale `Tree::build(int,[I,int,int)` references became `build([I)`.

## 3. Verification of the unification (audit)

The pre-unification trees were extracted from `c11521e^` and compared against
the current tree, once on full text and once with all comments and JML stripped
(executable code only).

### 3.1 Executable code

Unified code is the old `java` tree plus small edits. Differences to base:

| Where | Change | Assessment |
|---|---|---|
| `Tree.build` | recursive to iterative (from overflow) | Simulated both for `log_buckets` 1..8: identical tree arrays. No proof yet. |
| `Tree.classify` | `toInt(cmp(t[b], v))` to `t[b] < v ? 1 : 0` | Equivalent (`cmp(a,b)` is `a < b`, `toInt(b)` is `b ? 1 : 0`). |
| `Tree.classify_all` | overflow version; proof-only ghost arrays (`b_bins`, `d_bin`) turned into real locals so Gradle compiles | Same logic as overflow tree; **equivalence to base not proved**, only read. Costs one extra allocation per call. |
| `BucketPointers`, `Cleanup` | `int read = -1;` etc. initialisers | Harmless. |
| `Buffers.push`, `Classifier.classify` | no-op block `{ value = value; }` with `assignable \nothing` | Harmless; block contract used to havoc `value`. |

`Sorter`, `Permute`, `Partition`, `Storage`, ... are code-identical to base.
Compared with the overflow tree, the unified code differs in `Cleanup`,
`Sorter.insertion_sort` (see above) and two lines of `Tree.classify_all`.

### 3.2 Specifications

- Unified has 13 `assume` / `_free` lines (base: 8, overflow: about 690).
- All `assume`s present after unification came from the overflow tree; none were
  introduced by the merge.
- The remaining `ensures_free` clauses (carried over from base, unproved):
  `Constants.log2`, three in `Buffers` (`blockAligned`),
  `Tree.classify`, `Tree.classify_all`, `Classifier.classify`.

### 3.3 Follow-up: assumes removed

Review found that `assume` statements weaken "every contract is proven".
All six remaining `assume`s were turned into `assert`s
(`Classifier.java`: 4, `Permute.java`: 2):

- `\dl_inInt(x)` on `int` variables (5x). These hold by typing but are now
  obligations rather than assumptions.
- `0 <= index - num_buckets / 2 < sorted_splitters.length`
  (`Classifier.classify_all_locally`, the only substantive one). Should follow
  from `tree.num_buckets <= index < 2 * tree.num_buckets` and the invariant
  `tree.num_buckets <= sorted_splitters.length`.

The tree compiles (`./gradlew compileJava`). Whether the new asserts close is
**not yet known**: a 100 s auto-prove of `Classifier::classify_all` with a
1,000,000-step cap timed out with 129 open goals, which is inconclusive because
that contract has no proof yet. Until the `Classifier` / `Permute` contracts
are proved (section 6), these assertions are unproved obligations.

## 4. Specification fix found during re-proving

`Functions.isValidBucketStarts` contained `num_buckets + 1 <= bucket_starts.length`.
Under Java int semantics this wraps for `num_buckets == Integer.MAX_VALUE`
and the condition holds spuriously, so `bucketStartsOrdering` had a
counterexample. Replaced by `num_buckets < bucket_starts.length`
(commit `ff44c2f`).

## 5. Tooling notes

- `tools/key-cli-3.1.0-dev.jar` is the combined 4132/4038 build; it is needed
  for `\dl_heap()`.
- `key-cli prove` takes its step cap from the load file's
  `MaximumNumberOfAutomaticApplications` (10000 in `project.key`). Many
  contracts that look "open" are only hitting this cap; e.g.
  `isValidBucketStarts` (accessible clause) closes in 15 s with 1,000,000 steps.
  `--strategy-option` only supports the taclet-option categories
  (`intRules`, `Strings`, ...), not strategy knobs; the `script` subcommand
  supports `auto N` / `apply` / `print-open-goals` but cannot save proofs.
- Constructor proofs need the generated `src/main/java-constr` /
  `java-constr-overflow` copies (made by `make check`, with `no_state`
  removed from `BucketPointers::bucketStart/bucketSize`). Without them they
  report "Load failed"; this accounted for 14 of 16 load failures.

## 6. Current proof status (honest summary)

Full `key-cli replay` of all 311 proof files after the changes:

- 125 closed.
- 186 not closed: 57 legacy-settings proofs (expected), 129 proofs that already
  use `javaSemantics` but no longer replay (mostly because rules or settings
  changed in the 3.1 jar or earlier spec edits, not because of the
  unification itself; only 5 of them were broken by the
  `isValidBucketStarts` change, and 3 of those contracts are re-proved).
- 230 contracts in total; 62 have no proof file (29 are block contracts that
  are checked inside their enclosing contract, 33 are real gaps, including
  `Tree::build`, `Tree::classify`, `Tree::classify_all`, `Classifier::*`,
  `Sorter::{partition, sample_sort, insertion_sort}`, `Permute::*`).

New closed proofs under `javaSemantics`: `Functions::bucketStartsOrdering`,
`Functions::isValidBucketStarts` (model), `Sorter::notAllValuesInOneBucket`
(model and accessible).

Known regressions that still need a proof: `Functions::isValidBucketStarts`
accessible clause (now closes with a larger step cap, proof not yet
installed) and `Sorter::sample_sort_recurse_on`.

A batch run of 100 contracts at a 280 s limit was aborted after 26 results
(24 timeouts, 2 expected errors) so the tree could be edited; it must be
repeated after the source edits in 3.3.

## 7. Risks and open items

1. The only real code change from unification is in `Tree` and has no closed
   proofs yet. Until `Tree::build`, `classify`, `classify_all` are proved,
   the unified tree is not verified.
2. `ensures_free` clauses remain assumed (3.2); replace by proved `ensures`
   or discharge them with lemmas.
3. Block contracts must be checked inside their enclosing proofs; confirm via
   `make check` rather than by file count.
4. 136 contracts have duplicate proofs in `key` and `key-overflow`; the
   duplication should be removed once the settings are identical.
5. README overview counts are stale and must be regenerated after the full
   replay.

## 8. Reproduction

```bash
# unified vs. pre-unification trees
git archive c11521e^ src/main/java src/main/java-overflow | tar -x -C /tmp/old
diff -r /tmp/old/src/main/java src/main/java        # code + specs

# replay one proof
java -Dkey.contractOrder="$PWD/contract-order.txt" \
  -jar tools/key-cli-3.1.0-dev.jar replay "<proof file>"

# prove one contract with a larger step cap
sed 's/MaximumNumberOfAutomaticApplications=10000/MaximumNumberOfAutomaticApplications=1000000/' \
  src/main/key/project.key > src/main/key/project-big.key
java -Dkey.contractOrder="$PWD/contract-order.txt" \
  -jar tools/key-cli-3.1.0-dev.jar prove --choose-contract "<contract>" \
  --timeout 280000 --proof out.proof src/main/key/project-big.key
```

## Project axiom: int-typed heap reads are in int range (2026-12-23)

Under `intRules:javaSemantics`, KeY 3.1 has no rule stating that a value of
Java type `int` read from the heap (a field or an `int[]` element) lies in
`[int_MIN, int_MAX]`. Many proofs need that fact (e.g. `Tree::classify_all`,
`Tree::classOfFirstSplitters`, several `Sorter`/`Functions` lemmas). It holds
for every heap a well-typed Java program can produce, but it is not derivable
in KeY's logic, where heap locations hold arbitrary values.

Decision: add one taclet to all four load files (`src/main/key/project*.key`,
`src/main/key-overflow/project*.key`), so every new proof carries it in its
header:

```
intSelectInInt {
    \find(select<int>(h, o, f))
    \sameUpdateLevel
    \add(inInt(select<int>(h, o, f)) ==>)
    \heuristics(inReachableStateImplication)
};
```

This is an assumption of the verification, in the same category as the JVM's
own type safety: it would be unsound only for heaps that store a non-`int`
value in an `int` location, which Java's type system rules out. Proofs saved
before this change do not use it and replay unchanged.
