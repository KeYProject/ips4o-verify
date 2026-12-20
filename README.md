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

## Class and Contract Overview

### Existing int variant (unchanged)

The existing `de.wiesler` implementation under `src/main/java/` remains unchanged. Its full contract list is in `contracts/all.txt`, and its proofs are in `src/main/key/`.

| Class | Responsibility | Contracts proved / total |
| --- | --- | ---: |
| [`Constants`](src/main/java/de/wiesler/Constants.java) | Bucket/log constants and integer conversion helpers. | 2 / 2 |
| [`Increment`](src/main/java/de/wiesler/Increment.java) | Result pair for pointer increment operations. | 1 / 1 |
| [`PartitionResult`](src/main/java/de/wiesler/PartitionResult.java) | Result metadata for partitioning. | 1 / 1 |
| [`SampleParameters`](src/main/java/de/wiesler/SampleParameters.java) | Sampling parameters derived from input length. | 5 / 5 |
| [`Storage`](src/main/java/de/wiesler/Storage.java) | Reusable working arrays for the int variant. | 2 / 3 |
| [`Functions`](src/main/java/de/wiesler/Functions.java) | Slice utilities and sortedness predicates. | 16 / 20 |
| [`Buffers`](src/main/java/de/wiesler/Buffers.java) | Per-bucket sample buffers. | 23 / 28 |
| [`Tree`](src/main/java/de/wiesler/Tree.java) | Binary classifier tree over sorted splitters. | 1 / 9 |
| [`BucketPointers`](src/main/java/de/wiesler/BucketPointers.java) | Block read/write pointers and invariants. | 38 / 54 |
| [`Classifier`](src/main/java/de/wiesler/Classifier.java) | Bucket classifier. | 24 / 65 |
| [`Permute`](src/main/java/de/wiesler/Permute.java) | Block permutation machinery. | 1 / 60 |
| [`Cleanup`](src/main/java/de/wiesler/Cleanup.java) | Cleanup after permutation. | 3 / 46 |
| [`Partition`](src/main/java/de/wiesler/Partition.java) | In-place bucket partitioning phase. | 2 / 9 |
| [`Sorter`](src/main/java/de/wiesler/Sorter.java) | Top-level sorting entry points and sample-sort algorithm. | 22 / 46 |

### Double variant: classes, contracts, and verification status

The table below covers every class in `src/main/java-double/de/wiesler/doubles/`. Contract counts include operation contracts, model-behavior contracts, accessible clauses, and inline block contracts listed in `contracts/double/all.txt`.

- **Proved**: a closed KeY 3.1 proof file is committed under `src/main/key-double/` and replays closed with the checker.
- **Unproved**: the contract is present in source and `contracts/double/all.txt`, but no proof file is committed; the checker reports it as ignored when `--no-auto-mode` is used.
- **Inline**: a block contract proved together with its enclosing method; it is listed in `contracts/double/ignore.txt` and not checked separately.
- **Excluded**: `BucketPointers::bucketStart` and `BucketPointers::bucketSize` are excluded from standalone checks because `no_state` is removed for constructor checking (see `double-constr-src`).

The double variant currently has **225 contracts** across **15 classes**, with **133 proved**, **24 inline/excluded**, and **68 unproved** contracts. The KeY checker reports `126 successful / 99 ignored / 0 failure / 0 error` for `make check-double-methods` and `7 successful / 4 ignored / 0 failure / 0 error` for `make check-double-constructors`.

#### Class summary

| Class | Responsibility | Contracts proved / total | Status |
| --- | --- | ---: | --- |
| [`Ordering`](src/main/java-double/de/wiesler/doubles/Ordering.java) | Total-order predicates and executable comparisons for `double` (Java `Double.compare` semantics). | 13 / 13 | Complete |
| [`Constants`](src/main/java-double/de/wiesler/doubles/Constants.java) | Bucket/log constants and integer conversion helpers. | 2 / 2 | Complete |
| [`Increment`](src/main/java-double/de/wiesler/doubles/Increment.java) | Result pair for pointer increment operations. | 1 / 1 | Complete |
| [`PartitionResult`](src/main/java-double/de/wiesler/doubles/PartitionResult.java) | Result metadata for partitioning (bucket count and equality-bucket flag). | 1 / 1 | Complete |
| [`SampleParameters`](src/main/java-double/de/wiesler/doubles/SampleParameters.java) | Sampling parameters derived from input length. | 5 / 5 | Complete |
| [`Storage`](src/main/java-double/de/wiesler/doubles/Storage.java) | Reusable working arrays for splitters, tree nodes, buffers, swaps, and overflow. | 4 / 4 | Complete |
| [`Functions`](src/main/java-double/de/wiesler/doubles/Functions.java) | Slice utilities: counting, filling, copying, sample selection, and sortedness predicates. | 13 / 23 | Partial |
| [`Buffers`](src/main/java-double/de/wiesler/doubles/Buffers.java) | Per-bucket sample buffers with push, flush, and distribute operations. | 24 / 24 | Complete |
| [`Tree`](src/main/java-double/de/wiesler/doubles/Tree.java) | Binary classifier tree over sorted splitters. | 1 / 8 | Partial |
| [`BucketPointers`](src/main/java-double/de/wiesler/doubles/BucketPointers.java) | Block read/write pointers and classification/counting invariants. | 35 / 51 | Partial |
| [`Classifier`](src/main/java-double/de/wiesler/doubles/Classifier.java) | Bucket classifier, including equality-bucket support and local classification. | 14 / 39 | Partial |
| [`Permute`](src/main/java-double/de/wiesler/doubles/Permute.java) | Block placement, swapping, and permutation machinery. | 1 / 5 | Partial |
| [`Cleanup`](src/main/java-double/de/wiesler/doubles/Cleanup.java) | Cleanup of remaining classified slices after permutation. | 1 / 6 | Partial |
| [`Partition`](src/main/java-double/de/wiesler/doubles/Partition.java) | In-place bucket partitioning phase. | 2 / 3 | Partial |
| [`Sorter`](src/main/java-double/de/wiesler/doubles/Sorter.java) | Top-level sorting entry points and recursive sample-sort algorithm. | 16 / 40 | Partial |

#### Contract status by class

##### Ordering (13/13 proved)

| Contract | Kind | Status |
| --- | --- | --- |
| `less(double,double)` | operation | Proved |
| `same(double,double)` | operation | Proved |
| `totalLess(double,double)` | model | Proved |
| `totalLessAsymmetric(double,double)` | model | Proved |
| `totalLessIrreflexive(double)` | model | Proved |
| `totalLessTotal(double,double)` | model | Proved |
| `totalLessTransitive(double,double,double)` | model | Proved |
| `totalSame(double,double)` | model | Proved |
| `totalSameCongruentLeft(double,double,double)` | model | Proved |
| `totalSameCongruentRight(double,double,double)` | model | Proved |
| `totalSameReflexive(double)` | model | Proved |
| `totalSameSymmetric(double,double)` | model | Proved |
| `totalSameTransitive(double,double,double)` | model | Proved |

##### Constants (2/2 proved)

| Contract | Kind | Status |
| --- | --- | --- |
| `isLog2Of(int,int)` | model | Proved |
| `log2(int)` | operation | Proved |

##### Increment (1/1 proved)

| Contract | Kind | Status |
| --- | --- | --- |
| `Increment(boolean,int)` | operation | Proved |

##### PartitionResult (1/1 proved)

| Contract | Kind | Status |
| --- | --- | --- |
| `PartitionResult(int,boolean)` | operation | Proved |

##### SampleParameters (5/5 proved)

| Contract | Kind | Status |
| --- | --- | --- |
| `SampleParameters(int)` | operation | Proved |
| `isValidForLen(int)` | accessible | Proved |
| `isValidForLen(int)` | model | Proved |
| `log_buckets(int)` | operation | Proved |
| `oversampling_factor(int)` | operation | Proved |

##### Storage (4/4 proved)

| Contract | Kind | Status |
| --- | --- | --- |
| `Storage()` | operation | Proved |
| `createArray(int)` | operation | Proved |
| `createDoubleArray(int)` | operation | Proved |
| `$inv()` | accessible | Proved |

##### Functions (13/23 proved)

| Contract | Kind | Status |
| --- | --- | --- |
| `bucketStartsOrdering(int[],int,int)` | model | Proved |
| `copy_nonoverlapping(double[],int,double[],int,int)` | operation | Unproved |
| `copy_unique(double[],int,int,int,int,double[])` | operation | Unproved |
| `countElement(double[],int,int,double)` | accessible | Proved |
| `countElement(double[],int,int,double)` | model | Proved |
| `countElementSplit(double[],int,int,int)` | model | Proved |
| `fill(double[],int,int,double)` | operation | Proved |
| `fillInt(int[],int,int,int)` | operation | Proved |
| `isSortedIntSlice(int[],int,int)` | accessible | Proved |
| `isSortedIntSlice(int[],int,int)` | model | Unproved |
| `isSortedIntSliceTransitive(int[],int,int)` | accessible | Unproved |
| `isSortedIntSliceTransitive(int[],int,int)` | model | Unproved |
| `isSortedSeqTransitive(\seq)` | model | Proved |
| `isSortedSeqTransitiveFromSlice(int[],int,int)` | model | Proved |
| `isSortedSlice(double[],int,int)` | accessible | Unproved |
| `isSortedSlice(double[],int,int)` | model | Unproved |
| `isSortedSliceTransitive(double[],int,int)` | accessible | Unproved |
| `isSortedSliceTransitive(double[],int,int)` | model | Unproved |
| `isValidBucketStarts(int[],int)` | accessible | Unproved |
| `isValidBucketStarts(int[],int)` | model | Proved |
| `max(int,int)` | operation | Proved |
| `min(int,int)` | operation | Proved |
| `select_n(double[],int,int,int)` | operation | Proved |

##### Buffers (24/24 proved)

| Contract | Kind | Status |
| --- | --- | --- |
| `Buffers(double[],int[],int)` | operation | Proved |
| `align_to_next_block(int)` | operation | Proved |
| `blockAligned(int)` | model | Proved |
| `bufferElement(int,int)` | accessible | Proved |
| `bufferElement(int,int)` | model | Proved |
| `bufferLen(int)` | accessible | Proved |
| `bufferLen(int)` | model | Proved |
| `bufferSizeForBucketLen(int)` | model | Proved |
| `count()` | accessible | Proved |
| `count()` | model | Proved |
| `countElement(double)` | accessible | Proved |
| `countElement(double)` | model | Proved |
| `countElementInBucket(int,double)` | model | Proved |
| `distribute(int,double[],int,int,int,int)` | operation | Proved |
| `flush(int,double[],int,int)` | operation | Proved |
| `isBlockAligned(int)` | model | Proved |
| `isBlockAlignedAdd(int,int)` | model | Proved |
| `isBlockAlignedSub(int,int)` | model | Proved |
| `isClassifiedWith(Classifier)` | accessible | Proved |
| `isClassifiedWith(Classifier)` | model | Proved |
| `isEmpty()` | model | Proved |
| `len(int)` | operation | Proved |
| `push(int,double)` | operation | Proved |
| `$inv()` | accessible | Proved |

##### Tree (1/8 proved)

| Contract | Kind | Status |
| --- | --- | --- |
| `Tree(double[],double[],int)` | operation | Unproved |
| `build(int,double[],int,int)` | operation | Unproved |
| `classOfFirstSplitters()` | model | Unproved |
| `classify(double)` | accessible | Unproved |
| `classify(double)` | operation | Unproved |
| `classify_all(double[],int,int,int[])` | operation | Unproved |
| `isClassifiedAs(double,int)` | model | Proved |
| `$inv()` | accessible | Unproved |

##### BucketPointers (35/51 proved)

| Contract | Kind | Status |
| --- | --- | --- |
| `$init()` | block 0 | Inline |
| `BucketPointers(int[],int,int,int[])` | operation | Unproved |
| `alignedBoundariesKeepEnoughSpace(int,int)` | model | Proved |
| `bucketSize(int)` | model | Excluded |
| `bucketStart(int)` | model | Excluded |
| `countElement(double[],int,int,double[],double)` | model | Proved |
| `decrement_read(int)` | operation | Proved |
| `disjointBucketsAreaLemma(double[],int,int,int,int,int)` | model | Unproved |
| `disjointBucketsLemma(int)` | model | Unproved |
| `elementsToReadCountClassEq(Classifier,double[],int,int,int)` | model | Proved |
| `elementsToReadCountClassEqSplitBucket(Classifier,double[],int,int,int,int,boolean)` | model | Proved |
| `elementsToReadCountElement(double[],int,int,double)` | model | Proved |
| `elementsToReadCountElementSplitBucket(double[],int,int,int,int,boolean)` | model | Proved |
| `elementsToReadOfBucketBlockClassified(Classifier,double[],int,int,int)` | accessible | Unproved |
| `elementsToReadOfBucketBlockClassified(Classifier,double[],int,int,int)` | model | Proved |
| `elementsToReadOfBucketCountClassEq(Classifier,double[],int,int,int,int)` | accessible | Unproved |
| `elementsToReadOfBucketCountClassEq(Classifier,double[],int,int,int,int)` | model | Proved |
| `elementsToReadOfBucketCountElement(double[],int,int,int,double)` | accessible | Unproved |
| `elementsToReadOfBucketCountElement(double[],int,int,int,double)` | model | Proved |
| `hasRemainingRead(int)` | operation | Proved |
| `increment_write(int)` | operation | Unproved |
| `initialReadAreasBlockClassified(Classifier,double[],int,int)` | model | Proved |
| `initialReadAreasCount(double[],int,int)` | model | Proved |
| `initialReadAreasCountBucketElements(Classifier,double[],int,int)` | model | Proved |
| `initialReadAreasCountBucketElementsLemma(Classifier,double[],int,int)` | model | Proved |
| `initialReadAreasCountLemma(double[],int,int)` | model | Unproved |
| `isAtInitialBucketState(int)` | accessible | Proved |
| `isAtInitialBucketState(int)` | model | Proved |
| `isAtInitialState()` | model | Proved |
| `isValidBucketPointer(int)` | model | Proved |
| `lastReadOf(int)` | accessible | Proved |
| `lastReadOf(int)` | model | Unproved |
| `nextWriteOf(int)` | accessible | Proved |
| `nextWriteOf(int)` | model | Unproved |
| `overflowBucketCharacteristic(int,int)` | model | Proved |
| `overflowBucketUniqueLemma(int,int,int)` | model | Proved |
| `readIsMaximal(int,int,int,int)` | model | Proved |
| `remainingWriteCountOfBucket(int)` | accessible | Proved |
| `remainingWriteCountOfBucket(int)` | model | Proved |
| `toReadCountOfBucket(int)` | accessible | Proved |
| `toReadCountOfBucket(int)` | model | Proved |
| `write(int)` | operation | Unproved |
| `writtenCountOfBucket(int)` | accessible | Proved |
| `writtenCountOfBucket(int)` | model | Proved |
| `writtenElementsCountElement(double[],int,int,double[],double)` | model | Proved |
| `writtenElementsCountElementSplitBucket(double[],int,int,double[],int)` | model | Proved |
| `writtenElementsOfBucketClassified(Classifier,double[],int,int,double[],int)` | accessible | Unproved |
| `writtenElementsOfBucketClassified(Classifier,double[],int,int,double[],int)` | model | Proved |
| `writtenElementsOfBucketCountElement(double[],int,int,double[],int,double)` | accessible | Unproved |
| `writtenElementsOfBucketCountElement(double[],int,int,double[],int,double)` | model | Proved |
| `$inv()` | accessible | Proved |

##### Classifier (14/39 proved)

| Contract | Kind | Status |
| --- | --- | --- |
| `$init()` | block 0 | Inline |
| `Classifier(double[],double[],int,boolean)` | operation | Unproved |
| `allElementsCounted(double[],int,int,int[])` | accessible | Unproved |
| `allElementsCounted(double[],int,int,int[])` | model | Proved |
| `calculate_bucket_starts(double[],int,int,int,int[],Buffers)` | operation | Unproved |
| `classOf(double)` | accessible | Unproved |
| `classOf(double)` | model | Unproved |
| `classOfClassifiedBlockFromFirst(double[],int,int,int)` | model | Unproved |
| `classOfFirstSplitters()` | model | Unproved |
| `classOfTrans()` | model | Unproved |
| `classify(double)` | accessible | Unproved |
| `classify(double)` | operation | Unproved |
| `classify_all(double[],int,int,int[])` | operation | Unproved |
| `classify_locally(double[],int,int,int[],Buffers)` | operation | Unproved |
| `classify_locally_batched(double[],int,int,int[],Buffers)` | operation | Unproved |
| `countClassOfSliceEq(double[],int,int,int)` | accessible | Unproved |
| `countClassOfSliceEq(double[],int,int,int)` | model | Proved |
| `countClassOfSliceEqLemma(double[],int,int,int)` | model | Unproved |
| `countElement(double[],int,int,int,int,Buffers,double)` | accessible | Proved |
| `countElement(double[],int,int,int,int,Buffers,double)` | model | Proved |
| `equal_buckets()` | operation | Proved |
| `finish_batch(int[],double[],int,int,int,int,int[],Buffers)` | block 0 | Inline |
| `finish_batch(int[],double[],int,int,int,int,int[],Buffers)` | operation | Unproved |
| `from_sorted_samples(double[],double[],int,int)` | operation | Unproved |
| `isClassOfSlice(double[],int,int,int)` | accessible | Unproved |
| `isClassOfSlice(double[],int,int,int)` | model | Proved |
| `isClassOfSliceCopy(double[],int,double[],int,int,int)` | model | Unproved |
| `isClassOfSliceSplit(double[],int,int,int,int)` | model | Proved |
| `isClassifiedAs(double,int)` | model | Proved |
| `isClassifiedBlock(double[],int,int)` | accessible | Unproved |
| `isClassifiedBlock(double[],int,int)` | model | Proved |
| `isClassifiedBlocksRange(double[],int,int)` | accessible | Unproved |
| `isClassifiedBlocksRange(double[],int,int)` | model | Proved |
| `isClassifiedBlocksRangeSplit(double[],int,int,int)` | model | Unproved |
| `isClassifiedUntil(double[],int,int,int,int[],Buffers)` | accessible | Proved |
| `isClassifiedUntil(double[],int,int,int,int[],Buffers)` | model | Proved |
| `isValidBufferLen(int,int)` | model | Proved |
| `num_buckets()` | operation | Proved |
| `$inv()` | accessible | Unproved |

##### Permute (1/5 proved)

| Contract | Kind | Status |
| --- | --- | --- |
| `countBucketElementsEverywhere(double[],int,int,int,BucketPointers,Classifier)` | model | Proved |
| `permute(double[],int,int,Classifier,BucketPointers,double[],double[],double[])` | operation | Unproved |
| `place_block(int,double[],int,int,Classifier,BucketPointers,double[],double[],double[])` | operation | Unproved |
| `swap_block(int,double[],int,int,Classifier,BucketPointers,double[],double[],double[])` | block 0 | Inline |
| `swap_block(int,double[],int,int,Classifier,BucketPointers,double[],double[],double[])` | operation | Unproved |

##### Cleanup (1/6 proved)

| Contract | Kind | Status |
| --- | --- | --- |
| `cleanedUpSlice(double[],int,int,int,int,Classifier,int)` | accessible | Unproved |
| `cleanedUpSlice(double[],int,int,int,int,Classifier,int)` | model | Proved |
| `cleanup(double[],int,int,Buffers,int[],BucketPointers,Classifier,double[])` | block 0 | Inline |
| `cleanup(double[],int,int,Buffers,int[],BucketPointers,Classifier,double[])` | block 1 | Inline |
| `cleanup(double[],int,int,Buffers,int[],BucketPointers,Classifier,double[])` | block 2 | Inline |
| `cleanup(double[],int,int,Buffers,int[],BucketPointers,Classifier,double[])` | operation | Unproved |

##### Partition (2/3 proved)

| Contract | Kind | Status |
| --- | --- | --- |
| `allBucketsClassified(double[],int,int,Classifier,int[])` | model | Proved |
| `bucketCountsToTotalCount(double[],int,int,int[],int)` | model | Proved |
| `partition(double[],int,int,int[],Classifier,Storage)` | operation | Unproved |

##### Sorter (16/40 proved)

| Contract | Kind | Status |
| --- | --- | --- |
| `allBucketsInRangeSorted(double[],int,int,int[],int,int,int)` | model | Proved |
| `allBucketsPartitioned(double[],int,int,int[],int)` | model | Proved |
| `allBucketsPartitionedLemma(Classifier,double[],int,int,int[])` | model | Unproved |
| `base_case_sort(double[],int,int)` | operation | Proved |
| `bucketIndexFromOffset(int[],int,int)` | model | Unproved |
| `equalityBucketsInRange(double[],int,int,int[],int,int,int)` | model | Proved |
| `equalityBucketsLemma(Classifier,double[],int,int,int[])` | model | Unproved |
| `fallback_sort(double[],int,int)` | operation | Proved |
| `insertion_sort(double[],int,int)` | operation | Unproved |
| `isBucketPartitioned(double[],int,int,int,int)` | model | Proved |
| `isEqualityBucket(double[],int,int)` | accessible | Proved |
| `isEqualityBucket(double[],int,int)` | model | Proved |
| `nonEmptyBucketsLemma(Classifier,double[],int,int,int[])` | model | Proved |
| `notAllValuesInOneBucket(int[],int,int)` | accessible | Proved |
| `notAllValuesInOneBucket(int[],int,int)` | model | Proved |
| `notAllValuesInOneBucketLemma(int[],int,int)` | model | Proved |
| `partition(double[],int,int,int[],Storage)` | block 0 | Inline |
| `partition(double[],int,int,int[],Storage)` | block 1 | Inline |
| `partition(double[],int,int,int[],Storage)` | block 2 | Inline |
| `partition(double[],int,int,int[],Storage)` | block 3 | Inline |
| `partition(double[],int,int,int[],Storage)` | block 4 | Inline |
| `partition(double[],int,int,int[],Storage)` | operation | Unproved |
| `sample(double[],int,int,Storage)` | block 0 | Inline |
| `sample(double[],int,int,Storage)` | block 1 | Inline |
| `sample(double[],int,int,Storage)` | block 2 | Inline |
| `sample(double[],int,int,Storage)` | operation | Unproved |
| `sample_sort(double[],int,int,Storage)` | block 0 | Inline |
| `sample_sort(double[],int,int,Storage)` | block 1 | Inline |
| `sample_sort(double[],int,int,Storage)` | block 2 | Inline |
| `sample_sort(double[],int,int,Storage)` | operation | Unproved |
| `sample_sort_recurse_on(double[],int,int,Storage,int[],int,boolean,int)` | block 0 | Inline |
| `sample_sort_recurse_on(double[],int,int,Storage,int[],int,boolean,int)` | block 1 | Inline |
| `sample_sort_recurse_on(double[],int,int,Storage,int[],int,boolean,int)` | block 2 | Inline |
| `sample_sort_recurse_on(double[],int,int,Storage,int[],int,boolean,int)` | block 3 | Inline |
| `sample_sort_recurse_on(double[],int,int,Storage,int[],int,boolean,int)` | operation | Unproved |
| `smallBucketIsSorted(double[],int,int,int,int)` | model | Proved |
| `smallBucketsInRangeSorted(double[],int,int,int[],int,int,int)` | model | Proved |
| `sort(double[])` | operation | Proved |
| `sort(double[],int,int,Storage)` | operation | Proved |
| `sortednessFromPartitionSorted(double[],int,int,int[],int)` | model | Unproved |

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

The repository also contains a verified `double[]` variant in package
`de.wiesler.doubles` under [`src/main/java-double`](src/main/java-double),
with its proofs in [`src/main/key-double`](src/main/key-double).  It uses
Java's total order (`Double.compare` semantics: `-0.0 < +0.0`, all NaNs
equivalent and ordered after non-NaNs) via the proved `Ordering` helper.
Its functional proofs can be replayed with
```
make check-double
```
which runs the method and constructor checks against
[`contracts/double`](contracts/double) and
[`contract-order-double.txt`](contract-order-double.txt).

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
