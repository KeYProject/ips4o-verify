# Hand-over: unified int variant and overflow-aware verification

Date: 2026-12-21  
Branch: `unify-src`  
Local HEAD: `26cd510` (`origin/unify-src` is at `571f334`; 3 local commits are unpushed)

## Goal

The project counts as proven **iff every contract generated from the unified
source has a closed proof using overflow-aware settings and semantics**:

- `intRules:intRules:javaSemantics` for all proofs,
- `finalFields:finalFields:onHeap` additionally for constructor load files
  (`project-constr.key` / `key-overflow/project-constr.key`).

No proof using `arithmeticSemanticsIgnoringOF` / `arithmeticSemanticsCheckingOF`
or the removed legacy compatibility taclets satisfies the goal.

## Repository state

- Single source tree: `src/main/java/de/wiesler/` (the old
  `src/main/java-overflow` directory has been removed).
- Proof archives:
  - `src/main/key` — functional and constructor proofs,
  - `src/main/key-overflow` — overflow proofs and additional functional/tree
    lemmas.
- KeY tools:
  - `tools/key-cli-3.1.0-dev.jar` — built from
    `/home/local/weigl/oc-trees/key-combine-4132-4038/key.cli/build/libs/key-cli-3.1.0-dev.jar`
    (the combined 4132/4038 build; important because it supports
    `\dl_heap()` / embedded-DL program variables),
  - `tools/key-citool-1.7.0-mini.jar` — used by `make check` and CI.
- Obsolete files removed during this work: `src/main/java/de/wiesler/notes.tmp`,
  `src/main/java/de/wiesler/BMC.java`.
- Custom rule files removed: `tools/compat_legacy_check.key` and
  `tools/compat_legacy_ignore.key`, including all 61 `\include` lines that
  referenced them in proofs.

## Completed work

1. **Unified source trees**
   - Merged `src/main/java` and `src/main/java-overflow` into `src/main/java`.
   - Kept stronger non-free clauses where both trees had clauses
     (`requires` / `ensures` / `invariant` / `loop_invariant` beat `_free`).
   - Kept overflow-specific additions: `\dl_inInt` conditions,
     `SampleParameters.isInInt()`, iterative `Tree.build` + `pi`/search lemmas,
     updated `Tree.classify`/`classify_all`.
   - Restored the real `Sorter.fallback_sort`/`insertion_sort` implementation
     and the fallback-sort call in `Cleanup`.
   - In `Tree.classify_all`, converted proof-only ghost bookkeeping locals into
     real Java locals so the unified source compiles with Gradle.

2. **Proof source paths**
   - Updated all `src/main/key-overflow` proof headers from `java-overflow` to
     the unified `java` source, or to `java-constr-overflow` for constructor
     proofs.
   - Updated stale Tree `build(int,[I,int,int)` contract references to
     `build([I)` in `contracts/` and `contract-order.txt`.

3. **Build / verification tooling**
   - `Makefile` has a single `check` target that drives `keycitool.CheckerKt`
     (methods, constructors, overflow methods, overflow constructors); it
     prepares `src/main/java-constr` / `src/main/java-constr-overflow` copies
     with `no_state` removed from `BucketPointers::bucketStart`/`bucketSize`.
   - `.github/workflows/tests.yml` runs the same four verification shards
     directly via `keycitool.CheckerKt`.
   - `make run` / `make overflow-run` use `key-cli prove`.
   - README has a **Verification Overview** section with per-class contract
     coverage and proof-settings status.

4. **Removed custom KeY rules and attempted regeneration**
   - Deleted `tools/compat_legacy_check.key` and
     `tools/compat_legacy_ignore.key`; removed all proof `\include` lines.
   - Retried proving the 54 contracts / 63 proofs that depended on the legacy
     rules or old settings with `key-cli prove` under `javaSemantics`.
   - 3 proofs closed and were replaced:
     `BucketPointers::<inv>`, `Buffers::<inv>`, `Storage::<inv>`.
   - 51 contracts (60 proof files) still need new proofs.

## Current verification snapshot

From `key-cli list src/main/key/project.key` and checked-in proof files:

- **230 contracts** across 14 classes:
  - 54 `normal_behavior` operation contracts,
  - 106 `model_behavior` operation contracts,
  - 41 accessible clauses,
  - 29 `normal_behavior` block contracts.
- **311 `.proof` files** covering **168 distinct contracts**.
  - 136 contracts have proofs in both proof directories (duplicates).
  - **62 contracts have no proof file**: 29 are block contracts checked inline
    in their enclosing contracts; 33 non-block contracts still need explicit
    proofs.
- Proof settings currently:
  - 251 proofs use `intRules:javaSemantics`,
  - 55 use legacy `arithmeticSemanticsIgnoringOF`,
  - 5 use `arithmeticSemanticsCheckingOF`.
- Before removing the legacy rules, a full `key-cli replay` closed 170/311
  proofs. That replay has not been re-run after the removal; the 60 remaining
  legacy proof files are expected to fail until reproved.

### Known missing non-block proof obligations (33)

Major gaps include:

- `Tree::{build, classify, classify_all}`, `Tree::<inv>`, and several Tree
  model lemmas (`piLemmaLeft/Right`, `piLemmaUpperBound`, `piOf1`,
  `piInRangeUpper`, `binarySearchInvariantLemma`,
  `treeSearchInvariantLemmaImpl`).
- `Classifier::{classify_all, from_sorted_samples}` and accessible clauses
  (`classify`, `isClassifiedBlock`, `isClassifiedBlocksRange`,
  `isClassOfSlice`).
- `Sorter::{partition, sample_sort, insertion_sort}`, `Sorter::seqUpd`, and
  several `Sorter` model methods.
- `Permute::{permute, place_block, swap_block}` and `Permute` block contracts.
- `BucketPointers::{BucketPointers, increment_write, disjointBucketsAreaLemma,
  writtenElementsOfBucketCountElement}`.
- `Cleanup` block contracts, `Functions::{copy_nonoverlapping, copy_unique}`,
  `SampleParameters::{isInInt, ...}`, etc.

See the class table in `README.md` for counts per class.

## Why automatic re-proving currently fails

The removed legacy rules translated `addJint`/`modJint`/etc. directly to
mathematical operations, matching the old `arithmeticSemanticsIgnoringOF`
settings. Under `javaSemantics` the proof obligations now contain overflow
bounds/modulo reasoning.

Typical issue: `Functions::isValidBucketStarts` does not bound `num_buckets`
convincingly under Java int semantics; automatic proof of
`Functions::bucketStartsOrdering` produces an open goal with
`num_buckets = 2147483647` and unresolved `bucket + 1` overflow/modulo terms.
Similar missing `\dl_inInt`/range bounds likely affect many remaining proofs.
One auto-proof (`Sorter::fallback_sort`) ended in a KeY exception
(`IndexOutOfBoundsException`).

## Useful commands

Run from the repository root.

```bash
# Compile implementation
./gradlew compileJava

# List all contracts in the unified source
java -Dkey.contractOrder="contract-order.txt" \
  -jar tools/key-cli-3.1.0-dev.jar list src/main/key/project.key

# Replay one proof (proof paths are resolved relative to the proof file)
java -Dkey.contractOrder="$PWD/contract-order.txt" \
  -jar tools/key-cli-3.1.0-dev.jar replay \
  "src/main/key/de.wiesler.Constants(de.wiesler.Constants__log2(int)).JML normal_behavior operation contract.0.proof"

# Prove one contract with overflow-aware settings and save a proof
java -Dlogback.configurationFile=./gradle/disablelogging.xml \
  -Dkey.contractOrder="$PWD/contract-order.txt" \
  -jar tools/key-cli-3.1.0-dev.jar prove \
  --choose-contract "de.wiesler.Constants[de.wiesler.Constants::log2(int)].JML normal_behavior operation contract.0" \
  --timeout 60000 --proof /tmp/new-proof.proof \
  src/main/key/project.key

# Full keycitool check (slow; prepares java-constr / java-constr-overflow copies)
make check
```

Constructor proofs need the generated `src/main/java-constr` and
`src/main/java-constr-overflow` source copies with `no_state` removed (the
`check` target does this automatically). Use `-Dkey.contractOrder=...` when
calling `key-cli` / `CheckerKt` directly.

## Suggested next steps

1. **Fix specifications for overflow-aware arithmetic** (first priority):
   add explicit `\dl_inInt` / size bounds where old proofs relied on
   overflow-ignoring arithmetic; check `Functions::isValidBucketStarts` and
   other model-method contracts.
2. **Redo the 51 remaining legacy contracts** (60 proof files) under
   `intRules:javaSemantics`; either by repairing/new proofs or proof scripts.
   Do not reintroduce `compat_legacy_*.key`.
3. **Add proofs for the 33 missing non-block contracts**; verify block
   contracts inline through their enclosing proofs.
4. **Clean up duplicate/old proof files** (136 contracts currently have
   multiple proof copies; legacy proofs with non-javaSemantics settings should
   be replaced or removed).
5. **Re-run the full verification**:
   - `key-cli replay` over every proof file,
   - `make check` (all four `keycitool` groups / CI shards),
   - update README overview counts and only claim success once all 230
     contracts have closed overflow-aware proofs.
6. Push the local commits on `unify-src` / open the PR when ready.
