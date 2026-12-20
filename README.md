# A Formally Verified Efficient Sorting Routine For Java

This repostiory contains a sorting routine for Java programs that
combines two important properties that a decent algorithm should have: [2]
1. The implementation is competitively efficient.
2. The implementation is correct in all possible application cases.

The first point is shown empirically by benchmarking (see Section 5 of
[2] and the [Sascha Witt's
repository](https://github.com/SaschaWitt/ips4o-java-benchmark)). The
correctness of the implementation has been formally proven using the
[deductive verification engine KeY](https://www.key-project.org) with
which Java programs can be verified against a formal specification
using the [Java Modeling Language
(JML)](https://www.cs.ucf.edu/~leavens/JML/index.shtml).

You can use the algorithm in your Java programs by declaring a
maven/gradle dependency in your project (s. below).

## In-Place Super Scalar Sample Sort

The sorting algorithm [1] implemented in this project is a Java
implementation of in-place super scalar sample sort (ips4o), an award
winning highly efficient sorting routine that was algorithmically
engineered to make use of CPU features like caching, predictive
execution or SIMD.

The [source code](src/main/java) is based on [this Rust
rewrite](https://github.com/jwiesler/ips4o) of the [original paper
implementation](https://github.com/ips4o/ips4o).

The source code comprises approximately 900 lines of code. The JML
specification that annotates the Java code (in comments) adds another
2500 lines to the sources.

## Using ips4o in your project

You can use the following [maven coordinates](todo) to use `ips4o` in your JVM projects.


```groovy
dependencies {
    implementation("org.key-project.ips4o:ips4o-verify:1.0")
}
```

```xml
<dependency>
    <groupId>org.key-project.ips4o</groupId>
    <artifactId>ips4o-verify</artifactId>
    <version>1.0</version>
</dependency>
```

## Verified Properties

In this case study, the following properties of the Java ips4o implementation
have been specified and successfully verified:
1. **Sorting Property:** The array is sorted after the method invocation.
2. **Permutation Property:** The content of the input array after sorting is a permutation of the initial content.
3. **Exception Safety:** No uncaught exceptions are thrown.
4. **Memory Safety:** The implementation does not modify any previously allocated memory location except the entries of the input array.
5. **Termination:** Every method invocation terminates.
6. **Absence of Overflows:** During the execution of the method, no integer operation will overflow or underflow.

The top-level specification of the sorting routine reads as follows:
```
/*@ public normal_behaviour
  @ requires values.length <= Buffers.MAX_LEN;
  @
  @ ensures \dl_seqPerm(\dl_array2seq(values), \old(\dl_array2seq(values)));
  @ ensures Functions.isSortedSlice(values, 0, values.length);
  @
  @ assignable values[*];
  @*/
public static void sort(int[] values) { ... }
```

This repository contains the verified code incl. the specification and all proof files.

## Usage

### Compilation

In order to compile the sources invoke
```
./gradlew compileJava
```

In order to obtain a jar file with the binary class files of the implementation invoke
```
./gradlew jar
```
and find the jar file in `./build/libs/ips4o-verify-1.0.jar`.

### Verification

This repository uses the headless KeY 3.1.0 command-line interface
(`key-cli`) together with the KeY CI checker tool.  In order to prove
the contracts in the default load file, invoke
```
make run
```
The overflow proofs can be run similarly with
```
make overflow-run
```

To check whether all proofs can be replayed, invoke
```
make check
```
This may take some time (possible hours).

You find the respective KeY jars in the directory [`tools`](tools):
`key-cli-3.1.0-dev.jar` and `key-citool-1.7.0-mini.jar`.  The
[`Makefile`](Makefile) shows how to invoke the headless checker
(`io.github.wadoon.keycitool.CheckerKt`) for the normal and overflow
proofs.  Note that the interactive KeY GUI is not bundled here; use
`key-cli` (for example, `java -jar tools/key-cli-3.1.0-dev.jar prove
<load-file>.key`) or an external KeY 3.1.0 installation to inspect
proofs interactively.

The sources and proofs are located in [`src`](src) and can be loaded using
the KeY jars in [`tools`](tools).  The proof files are stored in the
KeY 3.1 proof format and replay with `key-cli replay`.  Proofs migrated
from the legacy KeY 2.11 proofs reference compatibility taclet files in
[`tools`](tools) (`compat_legacy_ignore.key` and
`compat_legacy_check.key`); keep these files alongside the proofs when
copying or archiving them.  Legacy KeY 2.11 proof files that no longer
matched the current sources or proof obligations were removed during
the migration.

The [`contracts`](contracts) folder contains listing of subsets of all
contracts used for filtering.  The proof statistics can be found in
[`statistics`](statistics).

Make sure to pass `-Dkey.contractOrder="<path to contract-order.txt>"`
to java such that the contract order file is loaded.

### Complete proof status by class

Every contract from `src/main/key/project.key` (211 total) is listed per class below.
Status legend:

- **Normal**: result in `make check-methods`.
  - `closed` — proof file in `src/main/key` replays closed.
  - `ignored (excluded: ...)` — excluded by `contracts/ignore.txt` or `contracts/constructors.txt`.
  - `ignored (overflow proof only)` — no normal proof; a proof exists under `src/main/key-overflow`.
  - `ignored (no proof)` — no matching proof file anywhere.
- **Overflow**: result in `make check-overflow-methods` for contracts selected by `contracts/overflow.txt`; otherwise `not selected` (with whether an unselected overflow proof file exists).
- **Constructors**: result for contracts in `contracts/constructors.txt` in `check-constructors` / `check-overflow-constructors`.

For `check-methods`, the 70 ignored obligations consist of 34 explicitly excluded contracts (22 inline block contracts, 10 constructors checked by the constructor targets, and 2 `no_state` model contracts) and 36 obligations skipped because no proof file exists under `src/main/key`. Of those 36, 12 have overflow proofs only and 24 currently have no proof file anywhere in the repository.

| Class | Contracts | Normal closed | Normal ignored | Overflow closed | Constructors closed (normal / overflow) |
|---|---:|---:|---:|---:|---:|
| BucketPointers | 51 | 41 | 10 | 2 | 0/1 (normal) / 0/1 (overflow) |
| Buffers | 24 | 23 | 1 | 5 | 1/1 (normal) / 1/1 (overflow) |
| Classifier | 39 | 24 | 15 | 6 | 0/1 (normal) / 1/1 (overflow) |
| Cleanup | 6 | 3 | 3 | 0 | — |
| Constants | 2 | 2 | 0 | 1 | — |
| Functions | 18 | 16 | 2 | 4 | — |
| Increment | 1 | 0 | 1 | 0 | 1/1 (normal) / 1/1 (overflow) |
| Partition | 3 | 2 | 1 | 1 | — |
| PartitionResult | 1 | 0 | 1 | 0 | 1/1 (normal) / 1/1 (overflow) |
| Permute | 5 | 1 | 4 | 0 | — |
| SampleParameters | 5 | 4 | 1 | 2 | 1/1 (normal) / 1/1 (overflow) |
| Sorter | 45 | 22 | 23 | 5 | — |
| Storage | 3 | 1 | 2 | 0 | 2/2 (normal) / 2/2 (overflow) |
| Tree | 8 | 2 | 6 | 0 | 0/2 (normal) / 0/2 (overflow) |
| **Total** | **211** | **141** | **70** | **26** | **6/10 (normal) / 7/10 (overflow)** |

#### BucketPointers

| Contract | Normal | Overflow | Constructors |
|---|---|---|---|
| `de.wiesler.BucketPointers::$init([I,int,int,[I)` — normal_behavior block contract.0 | ignored (no proof) | not selected | — |
| `java.lang.Object::$inv()` — accessible clause.0 | closed | not selected (proof present) | — |
| `de.wiesler.BucketPointers::alignedBoundariesKeepEnoughSpace(int,int)` — model_behavior operation contract.0 | closed | not selected (proof present) | — |
| `de.wiesler.BucketPointers::BucketPointers([I,int,int,[I)` — normal_behavior operation contract.0 | ignored (excluded: constructor) | ignored (excluded) | missing (both) |
| `de.wiesler.BucketPointers::bucketSize(int)` — model_behavior operation contract.0 | ignored (excluded: no_state model) | not selected (proof present) | — |
| `de.wiesler.BucketPointers::bucketStart(int)` — model_behavior operation contract.0 | ignored (excluded: no_state model) | not selected (proof present) | — |
| `de.wiesler.BucketPointers::countElement([I,int,int,[I,int)` — model_behavior operation contract.0 | closed | not selected (proof present) | — |
| `de.wiesler.BucketPointers::decrement_read(int)` — normal_behavior operation contract.0 | closed | ignored (no proof) | — |
| `de.wiesler.BucketPointers::disjointBucketsAreaLemma([I,int,int,int,int,int)` — model_behavior operation contract.0 | closed | not selected (proof present) | — |
| `de.wiesler.BucketPointers::disjointBucketsLemma(int)` — model_behavior operation contract.0 | ignored (overflow proof only) | not selected (proof present) | — |
| `de.wiesler.BucketPointers::elementsToReadCountClassEq(de.wiesler.Classifier,[I,int,int,int)` — model_behavior operation contract.0 | closed | not selected (proof present) | — |
| `de.wiesler.BucketPointers::elementsToReadCountClassEqSplitBucket(de.wiesler.Classifier,[I,int,int,int,int,boolean)` — model_behavior operation contract.0 | closed | not selected (proof present) | — |
| `de.wiesler.BucketPointers::elementsToReadCountElement([I,int,int,int)` — model_behavior operation contract.0 | closed | not selected (proof present) | — |
| `de.wiesler.BucketPointers::elementsToReadCountElementSplitBucket([I,int,int,int,int,boolean)` — model_behavior operation contract.0 | closed | not selected (proof present) | — |
| `de.wiesler.BucketPointers::elementsToReadOfBucketBlockClassified(de.wiesler.Classifier,[I,int,int,int)` — accessible clause.0 | closed | not selected | — |
| `de.wiesler.BucketPointers::elementsToReadOfBucketBlockClassified(de.wiesler.Classifier,[I,int,int,int)` — model_behavior operation contract.0 | closed | not selected (proof present) | — |
| `de.wiesler.BucketPointers::elementsToReadOfBucketCountClassEq(de.wiesler.Classifier,[I,int,int,int,int)` — accessible clause.0 | closed | not selected | — |
| `de.wiesler.BucketPointers::elementsToReadOfBucketCountClassEq(de.wiesler.Classifier,[I,int,int,int,int)` — model_behavior operation contract.0 | closed | not selected (proof present) | — |
| `de.wiesler.BucketPointers::elementsToReadOfBucketCountElement([I,int,int,int,int)` — accessible clause.0 | closed | not selected (proof present) | — |
| `de.wiesler.BucketPointers::elementsToReadOfBucketCountElement([I,int,int,int,int)` — model_behavior operation contract.0 | closed | not selected (proof present) | — |
| `de.wiesler.BucketPointers::hasRemainingRead(int)` — normal_behavior operation contract.0 | closed | closed | — |
| `de.wiesler.BucketPointers::increment_write(int)` — normal_behavior operation contract.0 | ignored (no proof) | ignored (no proof) | — |
| `de.wiesler.BucketPointers::initialReadAreasBlockClassified(de.wiesler.Classifier,[I,int,int)` — model_behavior operation contract.0 | closed | not selected (proof present) | — |
| `de.wiesler.BucketPointers::initialReadAreasCount([I,int,int)` — model_behavior operation contract.0 | closed | not selected (proof present) | — |
| `de.wiesler.BucketPointers::initialReadAreasCountBucketElements(de.wiesler.Classifier,[I,int,int)` — model_behavior operation contract.0 | closed | not selected (proof present) | — |
| `de.wiesler.BucketPointers::initialReadAreasCountBucketElementsLemma(de.wiesler.Classifier,[I,int,int)` — model_behavior operation contract.0 | closed | not selected (proof present) | — |
| `de.wiesler.BucketPointers::initialReadAreasCountLemma([I,int,int)` — model_behavior operation contract.0 | closed | not selected (proof present) | — |
| `de.wiesler.BucketPointers::isAtInitialBucketState(int)` — accessible clause.0 | closed | not selected | — |
| `de.wiesler.BucketPointers::isAtInitialBucketState(int)` — model_behavior operation contract.0 | closed | not selected (proof present) | — |
| `de.wiesler.BucketPointers::isAtInitialState()` — model_behavior operation contract.0 | closed | not selected (proof present) | — |
| `de.wiesler.BucketPointers::isValidBucketPointer(int)` — model_behavior operation contract.0 | closed | not selected (proof present) | — |
| `de.wiesler.BucketPointers::lastReadOf(int)` — accessible clause.0 | closed | not selected (proof present) | — |
| `de.wiesler.BucketPointers::lastReadOf(int)` — model_behavior operation contract.0 | ignored (overflow proof only) | not selected (proof present) | — |
| `de.wiesler.BucketPointers::nextWriteOf(int)` — accessible clause.0 | closed | not selected (proof present) | — |
| `de.wiesler.BucketPointers::nextWriteOf(int)` — model_behavior operation contract.0 | ignored (overflow proof only) | not selected (proof present) | — |
| `de.wiesler.BucketPointers::overflowBucketCharacteristic(int,int)` — model_behavior operation contract.0 | closed | not selected (proof present) | — |
| `de.wiesler.BucketPointers::overflowBucketUniqueLemma(int,int,int)` — model_behavior operation contract.0 | closed | not selected (proof present) | — |
| `de.wiesler.BucketPointers::readIsMaximal(int,int,int,int)` — model_behavior operation contract.0 | closed | not selected (proof present) | — |
| `de.wiesler.BucketPointers::remainingWriteCountOfBucket(int)` — accessible clause.0 | closed | not selected (proof present) | — |
| `de.wiesler.BucketPointers::remainingWriteCountOfBucket(int)` — model_behavior operation contract.0 | closed | not selected (proof present) | — |
| `de.wiesler.BucketPointers::toReadCountOfBucket(int)` — accessible clause.0 | closed | not selected (proof present) | — |
| `de.wiesler.BucketPointers::toReadCountOfBucket(int)` — model_behavior operation contract.0 | closed | not selected (proof present) | — |
| `de.wiesler.BucketPointers::write(int)` — normal_behavior operation contract.0 | ignored (overflow proof only) | closed | — |
| `de.wiesler.BucketPointers::writtenCountOfBucket(int)` — accessible clause.0 | closed | not selected (proof present) | — |
| `de.wiesler.BucketPointers::writtenCountOfBucket(int)` — model_behavior operation contract.0 | closed | not selected (proof present) | — |
| `de.wiesler.BucketPointers::writtenElementsCountElement([I,int,int,[I,int)` — model_behavior operation contract.0 | closed | not selected (proof present) | — |
| `de.wiesler.BucketPointers::writtenElementsCountElementSplitBucket([I,int,int,[I,int)` — model_behavior operation contract.0 | closed | not selected (proof present) | — |
| `de.wiesler.BucketPointers::writtenElementsOfBucketClassified(de.wiesler.Classifier,[I,int,int,[I,int)` — accessible clause.0 | closed | not selected | — |
| `de.wiesler.BucketPointers::writtenElementsOfBucketClassified(de.wiesler.Classifier,[I,int,int,[I,int)` — model_behavior operation contract.0 | closed | not selected (proof present) | — |
| `de.wiesler.BucketPointers::writtenElementsOfBucketCountElement([I,int,int,[I,int,int)` — accessible clause.0 | ignored (no proof) | not selected | — |
| `de.wiesler.BucketPointers::writtenElementsOfBucketCountElement([I,int,int,[I,int,int)` — model_behavior operation contract.0 | closed | not selected (proof present) | — |

#### Buffers

| Contract | Normal | Overflow | Constructors |
|---|---|---|---|
| `java.lang.Object::$inv()` — accessible clause.0 | closed | not selected (proof present) | — |
| `de.wiesler.Buffers::align_to_next_block(int)` — normal_behavior operation contract.0 | closed | closed | — |
| `de.wiesler.Buffers::blockAligned(int)` — model_behavior operation contract.0 | closed | not selected (proof present) | — |
| `de.wiesler.Buffers::bufferElement(int,int)` — accessible clause.0 | closed | not selected (proof present) | — |
| `de.wiesler.Buffers::bufferElement(int,int)` — model_behavior operation contract.0 | closed | not selected (proof present) | — |
| `de.wiesler.Buffers::bufferLen(int)` — accessible clause.0 | closed | not selected (proof present) | — |
| `de.wiesler.Buffers::bufferLen(int)` — model_behavior operation contract.0 | closed | not selected (proof present) | — |
| `de.wiesler.Buffers::Buffers([I,[I,int)` — normal_behavior operation contract.0 | ignored (excluded: constructor) | ignored (excluded) | closed (normal + overflow) |
| `de.wiesler.Buffers::bufferSizeForBucketLen(int)` — model_behavior operation contract.0 | closed | not selected (proof present) | — |
| `de.wiesler.Buffers::count()` — accessible clause.0 | closed | not selected (proof present) | — |
| `de.wiesler.Buffers::count()` — model_behavior operation contract.0 | closed | not selected (proof present) | — |
| `de.wiesler.Buffers::countElement(int)` — accessible clause.0 | closed | not selected (proof present) | — |
| `de.wiesler.Buffers::countElement(int)` — model_behavior operation contract.0 | closed | not selected (proof present) | — |
| `de.wiesler.Buffers::countElementInBucket(int,int)` — model_behavior operation contract.0 | closed | not selected (proof present) | — |
| `de.wiesler.Buffers::distribute(int,[I,int,int,int,int)` — normal_behavior operation contract.0 | closed | closed | — |
| `de.wiesler.Buffers::flush(int,[I,int,int)` — normal_behavior operation contract.0 | closed | closed | — |
| `de.wiesler.Buffers::isBlockAligned(int)` — model_behavior operation contract.0 | closed | not selected (proof present) | — |
| `de.wiesler.Buffers::isBlockAlignedAdd(int,int)` — model_behavior operation contract.0 | closed | not selected (proof present) | — |
| `de.wiesler.Buffers::isBlockAlignedSub(int,int)` — model_behavior operation contract.0 | closed | not selected (proof present) | — |
| `de.wiesler.Buffers::isClassifiedWith(de.wiesler.Classifier)` — accessible clause.0 | closed | not selected (proof present) | — |
| `de.wiesler.Buffers::isClassifiedWith(de.wiesler.Classifier)` — model_behavior operation contract.0 | closed | not selected (proof present) | — |
| `de.wiesler.Buffers::isEmpty()` — model_behavior operation contract.0 | closed | not selected (proof present) | — |
| `de.wiesler.Buffers::len(int)` — normal_behavior operation contract.0 | closed | closed | — |
| `de.wiesler.Buffers::push(int,int)` — normal_behavior operation contract.0 | closed | closed | — |

#### Classifier

| Contract | Normal | Overflow | Constructors |
|---|---|---|---|
| `de.wiesler.Classifier::$init([I,[I,int,boolean)` — normal_behavior block contract.0 | ignored (no proof) | not selected | — |
| `java.lang.Object::$inv()` — accessible clause.0 | ignored (overflow proof only) | not selected (proof present) | — |
| `de.wiesler.Classifier::allElementsCounted([I,int,int,[I)` — accessible clause.0 | closed | not selected (proof present) | — |
| `de.wiesler.Classifier::allElementsCounted([I,int,int,[I)` — model_behavior operation contract.0 | closed | not selected (proof present) | — |
| `de.wiesler.Classifier::calculate_bucket_starts([I,int,int,int,[I,de.wiesler.Buffers)` — normal_behavior operation contract.0 | ignored (overflow proof only) | closed | — |
| `de.wiesler.Classifier::Classifier([I,[I,int,boolean)` — normal_behavior operation contract.0 | ignored (excluded: constructor) | ignored (excluded) | normal missing; closed (overflow) |
| `de.wiesler.Classifier::classify(int)` — accessible clause.0 | ignored (no proof) | not selected | — |
| `de.wiesler.Classifier::classify(int)` — normal_behavior operation contract.0 | closed | ignored (no proof) | — |
| `de.wiesler.Classifier::classify_all([I,int,int,[I)` — normal_behavior operation contract.0 | ignored (no proof) | ignored (no proof) | — |
| `de.wiesler.Classifier::classify_locally([I,int,int,[I,de.wiesler.Buffers)` — normal_behavior operation contract.0 | closed | closed | — |
| `de.wiesler.Classifier::classify_locally_batched([I,int,int,[I,de.wiesler.Buffers)` — normal_behavior operation contract.0 | ignored (overflow proof only) | closed | — |
| `de.wiesler.Classifier::classOf(int)` — accessible clause.0 | closed | not selected (proof present) | — |
| `de.wiesler.Classifier::classOf(int)` — model_behavior operation contract.0 | closed | not selected (proof present) | — |
| `de.wiesler.Classifier::classOfClassifiedBlockFromFirst([I,int,int,int)` — model_behavior operation contract.0 | closed | not selected (proof present) | — |
| `de.wiesler.Classifier::classOfFirstSplitters()` — model_behavior operation contract.0 | ignored (overflow proof only) | not selected (proof present) | — |
| `de.wiesler.Classifier::classOfTrans()` — model_behavior operation contract.0 | ignored (overflow proof only) | not selected (proof present) | — |
| `de.wiesler.Classifier::countClassOfSliceEq([I,int,int,int)` — accessible clause.0 | closed | not selected (proof present) | — |
| `de.wiesler.Classifier::countClassOfSliceEq([I,int,int,int)` — model_behavior operation contract.0 | closed | not selected (proof present) | — |
| `de.wiesler.Classifier::countClassOfSliceEqLemma([I,int,int,int)` — model_behavior operation contract.0 | closed | not selected (proof present) | — |
| `de.wiesler.Classifier::countElement([I,int,int,int,int,de.wiesler.Buffers,int)` — accessible clause.0 | closed | not selected (proof present) | — |
| `de.wiesler.Classifier::countElement([I,int,int,int,int,de.wiesler.Buffers,int)` — model_behavior operation contract.0 | closed | not selected (proof present) | — |
| `de.wiesler.Classifier::equal_buckets()` — normal_behavior operation contract.0 | closed | closed | — |
| `de.wiesler.Classifier::finish_batch([I,[I,int,int,int,int,[I,de.wiesler.Buffers)` — normal_behavior block contract.0 | ignored (excluded: block contract) | not selected | — |
| `de.wiesler.Classifier::finish_batch([I,[I,int,int,int,int,[I,de.wiesler.Buffers)` — normal_behavior operation contract.0 | ignored (overflow proof only) | closed | — |
| `de.wiesler.Classifier::from_sorted_samples([I,[I,int,int)` — normal_behavior operation contract.0 | ignored (no proof) | ignored (no proof) | — |
| `de.wiesler.Classifier::isClassifiedAs(int,int)` — model_behavior operation contract.0 | closed | not selected (proof present) | — |
| `de.wiesler.Classifier::isClassifiedBlock([I,int,int)` — accessible clause.0 | ignored (no proof) | not selected | — |
| `de.wiesler.Classifier::isClassifiedBlock([I,int,int)` — model_behavior operation contract.0 | closed | not selected (proof present) | — |
| `de.wiesler.Classifier::isClassifiedBlocksRange([I,int,int)` — accessible clause.0 | ignored (no proof) | not selected | — |
| `de.wiesler.Classifier::isClassifiedBlocksRange([I,int,int)` — model_behavior operation contract.0 | closed | not selected (proof present) | — |
| `de.wiesler.Classifier::isClassifiedBlocksRangeSplit([I,int,int,int)` — model_behavior operation contract.0 | closed | not selected (proof present) | — |
| `de.wiesler.Classifier::isClassifiedUntil([I,int,int,int,[I,de.wiesler.Buffers)` — accessible clause.0 | closed | not selected (proof present) | — |
| `de.wiesler.Classifier::isClassifiedUntil([I,int,int,int,[I,de.wiesler.Buffers)` — model_behavior operation contract.0 | closed | not selected (proof present) | — |
| `de.wiesler.Classifier::isClassOfSlice([I,int,int,int)` — accessible clause.0 | ignored (no proof) | not selected | — |
| `de.wiesler.Classifier::isClassOfSlice([I,int,int,int)` — model_behavior operation contract.0 | closed | not selected (proof present) | — |
| `de.wiesler.Classifier::isClassOfSliceCopy([I,int,[I,int,int,int)` — model_behavior operation contract.0 | closed | not selected (proof present) | — |
| `de.wiesler.Classifier::isClassOfSliceSplit([I,int,int,int,int)` — model_behavior operation contract.0 | closed | not selected (proof present) | — |
| `de.wiesler.Classifier::isValidBufferLen(int,int)` — model_behavior operation contract.0 | closed | not selected (proof present) | — |
| `de.wiesler.Classifier::num_buckets()` — normal_behavior operation contract.0 | closed | closed | — |

#### Cleanup

| Contract | Normal | Overflow | Constructors |
|---|---|---|---|
| `de.wiesler.Cleanup::cleanedUpSlice([I,int,int,int,int,de.wiesler.Classifier,int)` — accessible clause.0 | closed | not selected | — |
| `de.wiesler.Cleanup::cleanedUpSlice([I,int,int,int,int,de.wiesler.Classifier,int)` — model_behavior operation contract.0 | closed | not selected (proof present) | — |
| `de.wiesler.Cleanup::cleanup([I,int,int,de.wiesler.Buffers,[I,de.wiesler.BucketPointers,de.wiesler.Classifier,[I)` — normal_behavior block contract.0 | ignored (excluded: block contract) | not selected | — |
| `de.wiesler.Cleanup::cleanup([I,int,int,de.wiesler.Buffers,[I,de.wiesler.BucketPointers,de.wiesler.Classifier,[I)` — normal_behavior block contract.1 | ignored (excluded: block contract) | not selected | — |
| `de.wiesler.Cleanup::cleanup([I,int,int,de.wiesler.Buffers,[I,de.wiesler.BucketPointers,de.wiesler.Classifier,[I)` — normal_behavior block contract.2 | ignored (excluded: block contract) | not selected | — |
| `de.wiesler.Cleanup::cleanup([I,int,int,de.wiesler.Buffers,[I,de.wiesler.BucketPointers,de.wiesler.Classifier,[I)` — normal_behavior operation contract.0 | closed | ignored (no proof) | — |

#### Constants

| Contract | Normal | Overflow | Constructors |
|---|---|---|---|
| `de.wiesler.Constants::isLog2Of(int,int)` — model_behavior operation contract.0 | closed | not selected (proof present) | — |
| `de.wiesler.Constants::log2(int)` — normal_behavior operation contract.0 | closed | closed | — |

#### Functions

| Contract | Normal | Overflow | Constructors |
|---|---|---|---|
| `de.wiesler.Functions::bucketStartsOrdering([I,int,int)` — model_behavior operation contract.0 | closed | not selected (proof present) | — |
| `de.wiesler.Functions::copy_nonoverlapping([I,int,[I,int,int)` — normal_behavior operation contract.0 | ignored (no proof) | ignored (no proof) | — |
| `de.wiesler.Functions::copy_unique([I,int,int,int,int,[I)` — normal_behavior operation contract.0 | ignored (no proof) | ignored (no proof) | — |
| `de.wiesler.Functions::countElement([I,int,int,int)` — accessible clause.0 | closed | not selected (proof present) | — |
| `de.wiesler.Functions::countElement([I,int,int,int)` — model_behavior operation contract.0 | closed | not selected (proof present) | — |
| `de.wiesler.Functions::countElementSplit([I,int,int,int)` — model_behavior operation contract.0 | closed | not selected (proof present) | — |
| `de.wiesler.Functions::fill([I,int,int,int)` — normal_behavior operation contract.0 | closed | closed | — |
| `de.wiesler.Functions::isSortedSeqTransitive(\seq)` — model_behavior operation contract.0 | closed | not selected (proof present) | — |
| `de.wiesler.Functions::isSortedSeqTransitiveFromSlice([I,int,int)` — model_behavior operation contract.0 | closed | not selected (proof present) | — |
| `de.wiesler.Functions::isSortedSlice([I,int,int)` — accessible clause.0 | closed | not selected (proof present) | — |
| `de.wiesler.Functions::isSortedSlice([I,int,int)` — model_behavior operation contract.0 | closed | not selected (proof present) | — |
| `de.wiesler.Functions::isSortedSliceTransitive([I,int,int)` — accessible clause.0 | closed | not selected (proof present) | — |
| `de.wiesler.Functions::isSortedSliceTransitive([I,int,int)` — model_behavior operation contract.0 | closed | not selected (proof present) | — |
| `de.wiesler.Functions::isValidBucketStarts([I,int)` — accessible clause.0 | closed | not selected (proof present) | — |
| `de.wiesler.Functions::isValidBucketStarts([I,int)` — model_behavior operation contract.0 | closed | not selected (proof present) | — |
| `de.wiesler.Functions::max(int,int)` — normal_behavior operation contract.0 | closed | closed | — |
| `de.wiesler.Functions::min(int,int)` — normal_behavior operation contract.0 | closed | closed | — |
| `de.wiesler.Functions::select_n([I,int,int,int)` — normal_behavior operation contract.0 | closed | closed | — |

#### Increment

| Contract | Normal | Overflow | Constructors |
|---|---|---|---|
| `de.wiesler.Increment::Increment(boolean,int)` — normal_behavior operation contract.0 | ignored (excluded: constructor) | ignored (excluded) | closed (normal + overflow) |

#### Partition

| Contract | Normal | Overflow | Constructors |
|---|---|---|---|
| `de.wiesler.Partition::allBucketsClassified([I,int,int,de.wiesler.Classifier,[I)` — model_behavior operation contract.0 | closed | not selected (proof present) | — |
| `de.wiesler.Partition::bucketCountsToTotalCount([I,int,int,[I,int)` — model_behavior operation contract.0 | closed | not selected (proof present) | — |
| `de.wiesler.Partition::partition([I,int,int,[I,de.wiesler.Classifier,de.wiesler.Storage)` — normal_behavior operation contract.0 | ignored (overflow proof only) | closed | — |

#### PartitionResult

| Contract | Normal | Overflow | Constructors |
|---|---|---|---|
| `de.wiesler.PartitionResult::PartitionResult(int,boolean)` — normal_behavior operation contract.0 | ignored (excluded: constructor) | ignored (excluded) | closed (normal + overflow) |

#### Permute

| Contract | Normal | Overflow | Constructors |
|---|---|---|---|
| `de.wiesler.Permute::countBucketElementsEverywhere([I,int,int,int,de.wiesler.BucketPointers,de.wiesler.Classifier)` — model_behavior operation contract.0 | closed | not selected (proof present) | — |
| `de.wiesler.Permute::permute([I,int,int,de.wiesler.Classifier,de.wiesler.BucketPointers,[I,[I,[I)` — normal_behavior operation contract.0 | ignored (no proof) | ignored (no proof) | — |
| `de.wiesler.Permute::place_block(int,[I,int,int,de.wiesler.Classifier,de.wiesler.BucketPointers,[I,[I,[I)` — normal_behavior operation contract.0 | ignored (no proof) | ignored (no proof) | — |
| `de.wiesler.Permute::swap_block(int,[I,int,int,de.wiesler.Classifier,de.wiesler.BucketPointers,[I,[I,[I)` — normal_behavior block contract.0 | ignored (excluded: block contract) | not selected | — |
| `de.wiesler.Permute::swap_block(int,[I,int,int,de.wiesler.Classifier,de.wiesler.BucketPointers,[I,[I,[I)` — normal_behavior operation contract.0 | ignored (no proof) | ignored (no proof) | — |

#### SampleParameters

| Contract | Normal | Overflow | Constructors |
|---|---|---|---|
| `de.wiesler.SampleParameters::isValidForLen(int)` — accessible clause.0 | closed | not selected (proof present) | — |
| `de.wiesler.SampleParameters::isValidForLen(int)` — model_behavior operation contract.0 | closed | not selected (proof present) | — |
| `de.wiesler.SampleParameters::log_buckets(int)` — normal_behavior operation contract.0 | closed | closed | — |
| `de.wiesler.SampleParameters::oversampling_factor(int)` — normal_behavior operation contract.0 | closed | closed | — |
| `de.wiesler.SampleParameters::SampleParameters(int)` — normal_behavior operation contract.0 | ignored (excluded: constructor) | ignored (excluded) | closed (normal + overflow) |

#### Sorter

| Contract | Normal | Overflow | Constructors |
|---|---|---|---|
| `de.wiesler.Sorter::allBucketsInRangeSorted([I,int,int,[I,int,int,int)` — model_behavior operation contract.0 | closed | not selected (proof present) | — |
| `de.wiesler.Sorter::allBucketsPartitioned([I,int,int,[I,int)` — model_behavior operation contract.0 | closed | not selected (proof present) | — |
| `de.wiesler.Sorter::allBucketsPartitionedLemma(de.wiesler.Classifier,[I,int,int,[I)` — model_behavior operation contract.0 | closed | not selected (proof present) | — |
| `de.wiesler.Sorter::base_case_sort([I,int,int)` — normal_behavior operation contract.0 | closed | closed | — |
| `de.wiesler.Sorter::bucketIndexFromOffset([I,int,int)` — model_behavior operation contract.0 | closed | not selected (proof present) | — |
| `de.wiesler.Sorter::equalityBucketsInRange([I,int,int,[I,int,int,int)` — model_behavior operation contract.0 | closed | not selected (proof present) | — |
| `de.wiesler.Sorter::equalityBucketsLemma(de.wiesler.Classifier,[I,int,int,[I)` — model_behavior operation contract.0 | closed | not selected (proof present) | — |
| `de.wiesler.Sorter::fallback_sort([I,int,int)` — normal_behavior operation contract.0 | closed | ignored (no proof) | — |
| `de.wiesler.Sorter::insertion_sort([I,int,int)` — normal_behavior operation contract.0 | ignored (no proof) | not selected | — |
| `de.wiesler.Sorter::isBucketPartitioned([I,int,int,int,int)` — model_behavior operation contract.0 | closed | not selected (proof present) | — |
| `de.wiesler.Sorter::isEqualityBucket([I,int,int)` — accessible clause.0 | closed | not selected (proof present) | — |
| `de.wiesler.Sorter::isEqualityBucket([I,int,int)` — model_behavior operation contract.0 | closed | not selected (proof present) | — |
| `de.wiesler.Sorter::nonEmptyBucketsLemma(de.wiesler.Classifier,[I,int,int,[I)` — model_behavior operation contract.0 | closed | not selected (proof present) | — |
| `de.wiesler.Sorter::notAllValuesInOneBucket([I,int,int)` — accessible clause.0 | closed | not selected (proof present) | — |
| `de.wiesler.Sorter::notAllValuesInOneBucket([I,int,int)` — model_behavior operation contract.0 | closed | not selected (proof present) | — |
| `de.wiesler.Sorter::notAllValuesInOneBucketLemma([I,int,int)` — model_behavior operation contract.0 | closed | not selected (proof present) | — |
| `de.wiesler.Sorter::partition([I,int,int,[I,de.wiesler.Storage)` — normal_behavior block contract.0 | ignored (excluded: block contract) | not selected | — |
| `de.wiesler.Sorter::partition([I,int,int,[I,de.wiesler.Storage)` — normal_behavior block contract.1 | ignored (excluded: block contract) | not selected | — |
| `de.wiesler.Sorter::partition([I,int,int,[I,de.wiesler.Storage)` — normal_behavior block contract.2 | ignored (excluded: block contract) | not selected | — |
| `de.wiesler.Sorter::partition([I,int,int,[I,de.wiesler.Storage)` — normal_behavior block contract.3 | ignored (excluded: block contract) | not selected | — |
| `de.wiesler.Sorter::partition([I,int,int,[I,de.wiesler.Storage)` — normal_behavior block contract.4 | ignored (excluded: block contract) | not selected | — |
| `de.wiesler.Sorter::partition([I,int,int,[I,de.wiesler.Storage)` — normal_behavior block contract.5 | ignored (excluded: block contract) | not selected | — |
| `de.wiesler.Sorter::partition([I,int,int,[I,de.wiesler.Storage)` — normal_behavior block contract.6 | ignored (excluded: block contract) | not selected | — |
| `de.wiesler.Sorter::partition([I,int,int,[I,de.wiesler.Storage)` — normal_behavior block contract.7 | ignored (excluded: block contract) | not selected | — |
| `de.wiesler.Sorter::partition([I,int,int,[I,de.wiesler.Storage)` — normal_behavior operation contract.0 | ignored (no proof) | ignored (no proof) | — |
| `de.wiesler.Sorter::sample([I,int,int,de.wiesler.Storage)` — normal_behavior block contract.0 | ignored (excluded: block contract) | not selected | — |
| `de.wiesler.Sorter::sample([I,int,int,de.wiesler.Storage)` — normal_behavior block contract.1 | ignored (excluded: block contract) | not selected | — |
| `de.wiesler.Sorter::sample([I,int,int,de.wiesler.Storage)` — normal_behavior block contract.2 | ignored (excluded: block contract) | not selected | — |
| `de.wiesler.Sorter::sample([I,int,int,de.wiesler.Storage)` — normal_behavior operation contract.0 | closed | closed | — |
| `de.wiesler.Sorter::sample_sort([I,int,int,de.wiesler.Storage)` — normal_behavior block contract.0 | ignored (excluded: block contract) | not selected | — |
| `de.wiesler.Sorter::sample_sort([I,int,int,de.wiesler.Storage)` — normal_behavior block contract.1 | ignored (excluded: block contract) | not selected | — |
| `de.wiesler.Sorter::sample_sort([I,int,int,de.wiesler.Storage)` — normal_behavior block contract.2 | ignored (excluded: block contract) | not selected | — |
| `de.wiesler.Sorter::sample_sort([I,int,int,de.wiesler.Storage)` — normal_behavior operation contract.0 | ignored (no proof) | ignored (no proof) | — |
| `de.wiesler.Sorter::sample_sort_recurse_on([I,int,int,de.wiesler.Storage,[I,int,boolean,int)` — normal_behavior block contract.0 | ignored (excluded: block contract) | not selected | — |
| `de.wiesler.Sorter::sample_sort_recurse_on([I,int,int,de.wiesler.Storage,[I,int,boolean,int)` — normal_behavior block contract.1 | ignored (excluded: block contract) | not selected | — |
| `de.wiesler.Sorter::sample_sort_recurse_on([I,int,int,de.wiesler.Storage,[I,int,boolean,int)` — normal_behavior block contract.2 | ignored (excluded: block contract) | not selected | — |
| `de.wiesler.Sorter::sample_sort_recurse_on([I,int,int,de.wiesler.Storage,[I,int,boolean,int)` — normal_behavior block contract.3 | ignored (no proof) | not selected | — |
| `de.wiesler.Sorter::sample_sort_recurse_on([I,int,int,de.wiesler.Storage,[I,int,boolean,int)` — normal_behavior block contract.4 | ignored (no proof) | not selected | — |
| `de.wiesler.Sorter::sample_sort_recurse_on([I,int,int,de.wiesler.Storage,[I,int,boolean,int)` — normal_behavior operation contract.0 | closed | closed | — |
| `de.wiesler.Sorter::seqUpd(\seq,int,int)` — model_behavior operation contract.0 | ignored (no proof) | not selected | — |
| `de.wiesler.Sorter::smallBucketIsSorted([I,int,int,int,int)` — model_behavior operation contract.0 | closed | not selected (proof present) | — |
| `de.wiesler.Sorter::smallBucketsInRangeSorted([I,int,int,[I,int,int,int)` — model_behavior operation contract.0 | closed | not selected (proof present) | — |
| `de.wiesler.Sorter::sort([I)` — normal_behavior operation contract.0 | closed | closed | — |
| `de.wiesler.Sorter::sort([I,int,int,de.wiesler.Storage)` — normal_behavior operation contract.0 | closed | closed | — |
| `de.wiesler.Sorter::sortednessFromPartitionSorted([I,int,int,[I,int)` — model_behavior operation contract.0 | closed | not selected (proof present) | — |

#### Storage

| Contract | Normal | Overflow | Constructors |
|---|---|---|---|
| `java.lang.Object::$inv()` — accessible clause.0 | closed | not selected (proof present) | — |
| `de.wiesler.Storage::createArray(int)` — normal_behavior operation contract.0 | ignored (excluded: constructor) | ignored (excluded) | closed (normal + overflow) |
| `de.wiesler.Storage::Storage()` — normal_behavior operation contract.0 | ignored (excluded: constructor) | ignored (excluded) | closed (normal + overflow) |

#### Tree

| Contract | Normal | Overflow | Constructors |
|---|---|---|---|
| `java.lang.Object::$inv()` — accessible clause.0 | closed | not selected | — |
| `de.wiesler.Tree::build(int,[I,int,int)` — normal_behavior operation contract.0 | ignored (excluded: constructor) | not selected | missing (both) |
| `de.wiesler.Tree::classify(int)` — accessible clause.0 | ignored (no proof) | not selected | — |
| `de.wiesler.Tree::classify(int)` — normal_behavior operation contract.0 | ignored (no proof) | ignored (no proof) | — |
| `de.wiesler.Tree::classify_all([I,int,int,[I)` — normal_behavior operation contract.0 | ignored (no proof) | ignored (no proof) | — |
| `de.wiesler.Tree::classOfFirstSplitters()` — model_behavior operation contract.0 | ignored (overflow proof only) | not selected (proof present) | — |
| `de.wiesler.Tree::isClassifiedAs(int,int)` — model_behavior operation contract.0 | closed | not selected (proof present) | — |
| `de.wiesler.Tree::Tree([I,[I,int)` — normal_behavior operation contract.0 | ignored (excluded: constructor) | ignored (excluded) | missing (both) |

## Caveats

* The overflow proofs have been conducted after the other proofs. The
  annotated sources can be found under
  [`src/main/java-overflow`](src/main/java-overflow). In them most
  artifacts are assumed without proving them (using the `_free`) since
  they have been shown in the original proof obligations.  They have
  to be loaded using the overflow load files under
  [`src/main/key-overflow`](src/main/key-overflow) and the
  `check-overflow-*` / `overflow-run` targets.  Both normal and overflow
  checks use the same KeY 3.1.0 CLI jar
  [`key-cli-3.1.0-dev.jar`](tools/key-cli-3.1.0-dev.jar); no separate
  overflow binary is required.
  
* The functional proofs of the methods `Tree::classify`,
  `Tree::classify_all` as well as `Tree::build` were mostly done
  together with their overflow checks, so that they are also to be
  found in the overflow directory.

* To run proofs in
  [`contracts/constructors.txt`](contracts/constructors.txt) the
  `no_state` modifier on `BucketPointers::bucketStart` and
  `BucketPointers::bucketSize` has to be removed. Both methods are
  only `no_state` when using the final heap which has a soundness
  problem with constructors. There is currently no nicer way to do
  this in KeY automatically. The Makefile takes care of this
  adaptation.

* To run the code use the `bench` branch which has the proper fallback sorting algorithm not commented out.

* The sampling function `Functions::select_n` may permute elements
  within the input array for a better sample distribution. It
  currently does not do anything (which is also a form of permutation
  ...), but the algorithm might be improved by adding randomness here.

## Publications

1. Axtmann, M., Ferizovic, D., Sanders, P., Witt, S.: [*Engineering
in-place (shared- memory) sorting
algorithms*](https://dl.acm.org/doi/full/10.1145/3505286). ACM
Transaction on Parallel Computing 9(1), 2:1– 2:62 (2022), see also
[github.com/ips4o](https://github.com/ips4o). Conference version in
ESA 2017

2. B. Beckert, P. Sanders, M. Ulbrich, J. Wiesler, and S. Witt:
   *Formally Verifying an Efficient Sorter*. TACAS 24.
