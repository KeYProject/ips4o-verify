# Verified `double` ips4o Variant Implementation Plan

> **For agentic workers:** REQUIRED SUB-SKILL: Use superpowers:executing-plans to implement this plan task-by-task. Steps use checkbox (`- [ ]`) syntax for tracking.

**Goal:** Add a self-contained verified `double[]` ips4o implementation in package `de.wiesler.doubles`, with JML specifications, closed KeY 3.1 functional proofs, tests, Makefile targets, and CI checks.

**Architecture:** Clone the verified `de.wiesler` implementation into a separate `src/main/java-double` source root, widening only payload values/splitters/buffers to `double` while keeping all index/storage metadata `int`. Add `Ordering` with proved total-order helpers matching `Double.compare`, express multiset preservation by `totalSame` counts for all `double` elements, and prove all functional contracts in `src/main/key-double`. No separate double overflow proof project is added.

**Tech Stack:** Java 8-compatible sources, JML, KeY 3.1 headless CLI/checker (`tools/key-cli-3.1.0-dev.jar`, `tools/key-citool-1.7.0-mini.jar`), JUnit 5, Gradle, GNU Make, GitHub Actions.

**Spec:** `docs/superpowers/specs/2026-12-20-double-variant-design.md`

## Global Constraints

- Keep existing `de.wiesler` int sources, specs, proof files, and targets unchanged.
- Use only `double` payload arrays and keep bucket/pointer/storage indices and lengths `int`.
- No raw payload `<`, `<=`, `==`, or `\dl_seqPerm` on double payloads; use `Ordering.less`/`same` and their `totalLess`/`totalSame` model predicates.
- Ordering follows IEEE/Java total order: NaNs equal one another and sort after all non-NaNs; `-0.0 < +0.0`.
- No `java-double-overflow`, `key-double-overflow`, or double overflow checker targets.
- Use official KeY 3.1 jars; proof files must replay closed with `key-cli replay`.
- Parallelize independent KeY proof runs where practical.
- Do not commit generated sources, build products, or temporary statistics.

## Review Focus

- NaN inputs in every comparison path preserve all NaNs and never split/duplicate them.
- Signed zero values preserve separate `-0.0` and `+0.0` counts and sort with `-0.0 < +0.0`.
- Infinities and mixed finite/infinite arrays sort at the extremes without false overflow assumptions.
- Empty and singleton arrays/ranges satisfy contracts and terminate.
- Existing int CI targets and tests remain unaffected.

---

### Task 1: Double source tree and `Ordering`

**Files:**
- Create: `src/main/java-double/de/wiesler/doubles/Ordering.java`
- Create: `src/main/java-double/de/wiesler/doubles/{Constants,Increment,PartitionResult,SampleParameters,Storage,Tree,Classifier,Functions,Buffers,BucketPointers,Partition,Permute,Cleanup,Sorter}.java`
- Test: `src/test/java/de/wiesler/doubles/DoubleTestCases.java`

- [ ] Add `Ordering` with `totalLess`, `totalSame`, executable `strictfp less`/`same`, and named order-law model lemmas.
- [ ] Clone algorithm classes to `de.wiesler.doubles`, converting payload arrays and payload model parameters to `double[]`/`double` and all comparisons to `Ordering`.
- [ ] Replace payload multiset/permutation specifications with `countElement` under `Ordering.totalSame` and block-contract snapshots.
- [ ] Add double JUnit tests for random, sorted, reverse, duplicates, signed zero, infinities, NaN, empty, and singleton arrays.
- [ ] Run `./gradlew test` and verify int and double tests pass.
- [ ] Commit.

### Task 2: Double KeY load files, contract lists, and Makefile

**Files:**
- Create: `src/main/key-double/project.key`, `src/main/key-double/project-constr.key`
- Create: `contracts/double/{all,methods,constructors,model-methods,ignore}.txt`, `contract-order-double.txt`
- Modify: `Makefile`

- [ ] Add functional and constructor KeY load files pointing at the double source roots with existing KeY 3.1 settings.
- [ ] Generate double contract lists and ordered contract list.
- [ ] Add `double-constr-src`, `double-run`, `check-double-methods`, `check-double-constructors`, `check-double` Makefile targets; include double in `check`.
- [ ] Verify `key-cli list` loads all expected double contracts.
- [ ] Commit.

### Task 3: Closed KeY 3.1 double proofs

**Files:**
- Create: `src/main/key-double/**/*.proof`

- [ ] Prove `Ordering` helper and order-law contracts first.
- [ ] Prove remaining model and method contracts, adding proved model lemmas/assertions where needed, and save closed proofs in `src/main/key-double`.
- [ ] Parallelize independent KeY prove/replay runs.
- [ ] Verify every double proof replays closed with `key-cli replay` and `make check-double` passes.
- [ ] Commit.

### Task 4: CI and final verification

**Files:**
- Modify: `.github/workflows/tests.yml`
- Modify: `README.md` if double usage/verification notes are needed

- [ ] Add double proof replay jobs and keep existing int jobs and Gradle test coverage.
- [ ] Run existing int targets untouched (at least compile/test and representative checks).
- [ ] Run `make check-double` and `./gradlew test`.
- [ ] Remove generated `src/main/java-double-constr*`, statistics files, and temporary artifacts; verify clean status.
- [ ] Commit.
