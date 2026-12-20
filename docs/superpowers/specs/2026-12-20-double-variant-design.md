# Design: Verified `double` ips4o variant

**Date:** 2026-12-20
**Branch:** `key3-double` (new branch from `key3`)

## Intent and why

Add a second, self-contained ips4o variant for `double[]` values with matching JML specifications, KeY 3.1 proof projects, tests, Makefile targets, and CI checks. The existing verified `int` implementation and its proofs remain untouched on the branch so both variants can be developed and checked side by side.

The double variant uses the same algorithm and auxiliary data structures as the int variant, but values and sampled splitters are `double` and all payload comparisons follow Java's total order (`Double.compare` semantics): `-0.0 < +0.0`, finite values are ordered numerically, infinities extend the order, and all NaN values are ordered after finite/infinite values and equivalent to one another for sorting and multiset purposes.

## Goals

- Add package `de.wiesler.doubles` alongside `de.wiesler`, available from a separate source root so KeY load files and CI can verify both variants independently.
- Represent sorted/sampled payloads as `double[]` throughout the double implementation; keep indices, lengths, bucket starts, tree topology, and storage bookkeeping as `int[]`/`int`.
- Add a specified total-order helper in the double package, with a proved JML contract, and use it for every payload comparison. Do not rely on raw Java `<`/`<=`/`==` for double values in specifications or algorithm conditions.
- Specify and prove functional correctness, including sortedness, permutation/multiset preservation under total-order equivalence, exception freedom, memory safety, termination, and the existing auxiliary model-method lemmas.
- Port the functional proof project (`key-double`), including its constructor proof project, to closed KeY 3.1 proof files. Do not add a separate overflow proof project for the double variant.
- Add double-specific JUnit tests, contract lists, contract-order file, Makefile targets, and CI jobs.

## Non-goals

- Changing the existing `de.wiesler` int implementation, specifications, proofs, or public API.
- A shared generic/boxed core for both primitive types.
- Supporting `float`, boxed `Double[]`, arbitrary comparators, or stable/adaptive sorting.
- A separate double overflow proof project (`java-double-overflow` / `key-double-overflow`) or double overflow checker targets.
- Performance benchmarking or changing the algorithm's complexity.

## Constraints

- Use the official KeY 3.1 CLI/checker jars in `tools/` (`key-cli-3.1.0-dev.jar`, `key-citool-1.7.0-mini.jar`) and the existing checker invocation pattern.
- Keep the project compatible with the repository's Java 8 compilation target.
- Existing int targets (`make check-methods`, `make check-constructors`, and the existing int overflow targets) and tests must continue to pass.
- Proof files must be closed KeY 3.1 proofs verified with `key-cli replay`, not legacy KeY 2.11 files.
- Do not commit generated source copies such as `src/main/java-constr*`, build outputs, or temporary checker statistics.

## Approaches considered

1. **Cloned package with a total-order helper (chosen).** Copy the algorithm and proof structure into a separate double package/source roots, replace payload arrays/comparisons, and prove a small total-order helper once. Keeps the verified int variant intact and gives clear proof boundaries.
2. **Shared generic/boxed core.** Refactor one algorithm parameterized by an element/comparison abstraction. Less duplication, but requires changing the verified int code and all proofs, and primitive arrays/generics are awkward in KeY.
3. **Minimal wrapper over int proofs.** Adapt the int implementation or proof infrastructure with a thin double adapter. Rejected because it cannot establish a genuine double total-order sorter without changing core obligations.

## Detailed design

### Source layout

- `src/main/java-double/de/wiesler/doubles/` — package `de.wiesler.doubles`, containing the double implementation and JML annotations.
- `src/main/key-double/{project.key,project-constr.key}` — functional and constructor proof load files with `\javaSource "../java-double"` (and `"../java-double-constr"` for constructor checks).
- Double proof files live under `src/main/key-double/` in the same convention as the int proofs. No `key-double-overflow` proof project is added.
- Double contract lists live in a dedicated `contracts/double/` directory (`all.txt`, `methods.txt`, `constructors.txt`, `model-methods.txt`, `ignore.txt`); `contract-order-double.txt` at the repository root provides the contract order for double checks.

### Payload vs metadata types

The double copy changes payload-carrying arrays and model parameters from `int` to `double`:

- `double[]`: main `values` slices, sample/splitter buffers, `Storage.splitters`, `Classifier.sorted_splitters`, `Tree.sorted_splitters`, value-carrying `Buffers.buffer`, `Permute` swap arrays, `Cleanup` overflow/value arrays, and model-method `values`/`element` parameters.
- `int`/`int[]`: all indices, lengths, ranges, bucket counts, `bucket_starts`, classifier tree indices, `Classifier.tree`, `BucketPointers` pointer arrays, `Storage.tree/bucket_pointers/indices`, and loop/bookkeeping variables.
- Constants and control flow remain the same unless a double comparison needs the ordering helper.

### Total ordering and specifications

#### KeY 3.1 representation and parser constraints

KeY 3.1 models `double` as a JavaDL sort translated by its SMT handler to SMT-LIB `Float64` (IEEE-754 binary64, round-to-nearest-even). The built-in predicates `ltDouble`/`leqDouble`/`eqDouble` and `doubleIsNaN`/`doubleIsInfinite`/`doubleIsZero`/`doubleIsNegative`/`doubleIsPositive` are bit-precise IEEE operations: `eqDouble` is IEEE `==` (NaN unequal to itself, `-0.0 == +0.0`), and the ordering predicates are false for NaN. Java program comparisons translate to these predicates; JML text `==` on doubles, however, translates to JavaDL logical equality on the `double` sort, not IEEE `==`. Therefore specifications and algorithm code must not use raw `==`/`<`/`<=` on payload doubles except inside the total-order helper definition and executable helper implementation.

Two KeY 3.1 details constrain the helper syntax:

- The JML grammar's `fpOperator` production omits `\fp_zero` even though `DoubleLDT` supports it. Express "is zero" for non-NaN values as `a <= 0.0d && a >= 0.0d` instead; `\fp_nan` and `\fp_negative` are accepted.
- The project choice `floatRules:strictfpOnly` requires exact strictfp rules for floating-point arithmetic. The executable helper that tests the sign of zero via division is declared `strictfp`; its class can be `strictfp` as well. Division by zero yields signed infinity under the strictfp/IEEE rules used by KeY's SMT translation.

#### `de.wiesler.doubles.Ordering`

Introduce `Ordering` with executable methods (used by algorithm code) and differently named model predicates (used in JML):

- `static model boolean totalLess(double a, double b)`:
  ```java
  return !\fp_nan(a) &&
      (\fp_nan(b) ||
       a < b ||
       (a <= 0.0d && a >= 0.0d &&
        b <= 0.0d && b >= 0.0d &&
        \fp_negative(a) && !\fp_negative(b)));
  ```
  This is exactly `Double.compare(a, b) < 0` for all IEEE binary64 values: every non-NaN value precedes NaN, NaN is not less than NaN, ordinary numeric order applies otherwise, and `-0.0 < +0.0`.
- `static model boolean totalSame(double a, double b)` = `!totalLess(a, b) && !totalLess(b, a)` (equivalence class of the total order: all NaN bit patterns are equivalent, signed zeros are distinct).
- `public static strictfp boolean less(double a, double b)` with `ensures \result == totalLess(a, b)` and `assignable \strictly_nothing`:
  ```java
  if (a != a) return false;
  if (b != b) return true;
  if (a < b) return true;
  if (a > b) return false;
  return a == 0.0 && 1.0 / a < 0.0 && !(b == 0.0 && 1.0 / b < 0.0);
  ```
  This avoids relying on `Double.compare`, which is not specified in KeY's JavaRedux.
- `public static boolean same(double a, double b)` = `!less(a, b) && !less(b, a)` with `ensures \result == totalSame(a, b)` and `assignable \strictly_nothing`.

The following named model-behavior lemmas are required so algorithm proofs can use the order laws explicitly rather than deriving them from raw comparisons. Each returns its formula and has `ensures \result`, and each is included in the double contract lists and contract order:

- `totalLessIrreflexive(double a)`: `!totalLess(a, a)`.
- `totalLessAsymmetric(double a, double b)`: `totalLess(a, b) ==> !totalLess(b, a)`.
- `totalLessTransitive(double a, double b, double c)`: `totalLess(a, b) && totalLess(b, c) ==> totalLess(a, c)`.
- `totalLessTotal(double a, double b)`: `totalLess(a, b) || totalLess(b, a) || totalSame(a, b)`.
- `totalSameReflexive(double a)`, `totalSameSymmetric(double a, double b)`, `totalSameTransitive(double a, double b, double c)`.
- `totalSameCongruentLeft(double a, double b, double c)`: `totalSame(a, b) && totalLess(a, c) ==> totalLess(b, c)` and `totalSameCongruentRight` for the right argument.

#### Specification changes throughout the double package

- Sortedness of payload slices: nondecreasing under total order, i.e. `!Ordering.totalLess(values[i + 1], values[i])` for adjacent elements, and the transitive form uses `!Ordering.totalLess(values[i], values[j])`.
- Bucket starts and other integer metadata keep integer sortedness predicates; give them distinct names such as `isSortedIntSlice`/`isSortedIntSliceTransitive` so they are not confused with double payload sortedness. `isSortedSeqTransitive` for `bucket_starts` remains int-based.
- Partitioning: bucket separation uses `Ordering.totalLess(values[i], values[j])` in specs and `Ordering.less(values[i], values[j])` in code where the int version used `<`.
- Equality buckets and duplicates: adjacent/membership equality uses `Ordering.totalSame` in specs and `Ordering.same` in code; `copy_unique` uses `Ordering.less` for strict uniqueness so NaNs are not duplicated.
- Permutation/multiset preservation under total-order equivalence is defined by per-element counts, not `\dl_seqPerm`:
  - `Functions.countElement(double[] values, int begin, int end, double element)` returns `(\num_of int i; begin <= i < end; Ordering.totalSame(values[i], element))`.
  - Every former `\dl_seqPerm(\dl_seq_def_workaround(begin, end, values), \old(\dl_seq_def_workaround(begin, end, values)))` becomes
    ```java
    (\forall double element; true;
        Functions.countElement(values, begin, end, element) ==
        \old(Functions.countElement(values, begin, end, element)))
    ```
    and copy operations use the same quantifier comparing `countElement(dest, ...)` with `countElement(src, ...)`.
  - The quantifier ranges over all KeY `double` values, i.e. all IEEE binary64 bit patterns including NaN payloads, infinities, and signed zeros. Since `totalSame` is an equivalence relation collapsing all NaNs and distinguishing signed zeros, equal counts for all `double element` exactly characterize multiset preservation modulo total-order equivalence: NaNs are preserved as an equivalence class, while counts of `-0.0` and `+0.0` are preserved separately.
  - No `\dl_seqPerm`, no `\dl_seq_def_workaround`, and no raw `==` remains on double payloads. Where intermediate statements need a snapshot of the multiset, use block contracts with `\old(countElement(...))` or direct current-state formulas; do not store payload snapshots as untyped `\seq` values. Add and prove count-split/update lemmas analogous to the existing int `Functions.countElement` lemmas.
- Frame/accessibility/assignability/freshness contracts mirror the int package with `double[]` payload slices and unchanged metadata arrays.

All algorithm comparisons of payload values in `Sorter`, `Partition`, `Classifier`, `Tree`, `Permute`, and helper methods use `Ordering.less`/`Ordering.same` in code and `Ordering.totalLess`/`Ordering.totalSame` in specifications; no raw `<`/`<=`/`==` remains on double payload expressions.

### Proof strategy

- Prove `Ordering.less`/`same` and all `Ordering.total*` lemma contracts first in the double functional project.
- Port the existing contract/proof structure class by class, replacing int-payload contracts with the double specifications above. Proofs may use the existing KeY 3.1 SMT translation to bit-precise floating-point solvers (Z3/CVC5) for the order laws and helper contracts.
- Reuse the KeY 3.1 checker workflow and compatibility include files where an adapted proof needs old rule-schema aliases; newly generated proofs must be saved in closed KeY 3.1 format.
- No special overflow proof project is created for the double variant: there is no `src/main/java-double-overflow`, `src/main/key-double-overflow`, or double overflow contract/target set. The existing int overflow proof setup remains unchanged. The double functional proofs and order-law specifications cover NaN, infinities, and signed zeros; no separate double overflow claim is made.
- Constructor proof projects mirror the existing `finalFields:onHeap` settings for `project-constr.key`.
- All proof files under `src/main/key-double` must replay closed with `key-cli replay` before completion.

### Tests, Makefile, CI

- Add `src/test/java/de/wiesler/doubles/DoubleTestCases.java` covering random arrays, already sorted/reverse arrays, all-equal arrays, duplicates, `-0.0`/`+0.0`, infinities, NaNs, and empty/singleton ranges; assert sortedness under `Double.compare` and multiset preservation under `Ordering.same`. Tests call the double `Sorter.sort(double[])` entry point.
- Extend `Makefile` with double load/prove targets, a generated-source helper target (`src/main/java-double-constr`), and checker targets `check-double-methods` and `check-double-constructors`, using `contract-order-double.txt` and `contracts/double/`. Add a `check-double` aggregate and include the double targets in `check`.
- Extend `.github/workflows/tests.yml` with the two double proof replay matrix jobs and keep `compile_and_test` covering both primitive variants.

## Acceptance criteria

- New branch `key3-double` contains the paired double source/proof/test layout, while existing int sources and proofs remain unchanged.
- `key-cli list` loads all four double load files and lists the expected double contracts.
- `./gradlew test` passes all existing int tests and the new double tests.
- Every `.proof` file in `src/main/key-double` is closed KeY 3.1 format and passes `key-cli replay`. No double overflow proof project, contract list, or CI target is introduced.
- All double Makefile/CI replay targets pass; existing int targets continue to pass.
- No generated source/build/temp artifacts or untracked statistics files remain in the commit.
