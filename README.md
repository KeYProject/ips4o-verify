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
are specified:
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

This repository contains the annotated source code, its specifications, and
the proof files.

## Verification Overview

The project counts as verified only if **every contract** generated from the
unified source has a **closed proof** whose proof settings use overflow-aware
Java arithmetic semantics (`intRules:javaSemantics`). Proofs generated from
the constructor load files additionally use `finalFields:onHeap`.

The unified implementation lives in [`src/main/java`](src/main/java). The
existing proof archives are kept separately in
[`src/main/key`](src/main/key) (functional and constructor proofs) and
[`src/main/key-overflow`](src/main/key-overflow) (overflow proofs and
additional functional/tree lemmas).

### Contract and proof snapshot

The numbers below are from `key-cli list src/main/key/project.key` and the
proof files currently checked into the repository:

| Class | Responsibility | Contracts | Proof file present | No proof file |
| --- | --- | ---: | ---: | ---: |
| [`BucketPointers`](src/main/java/de/wiesler/BucketPointers.java) | Block read/write pointers and invariants. | 51 | 46 | 5 |
| [`Buffers`](src/main/java/de/wiesler/Buffers.java) | Per-bucket sample buffers. | 25 | 24 | 1 |
| [`Classifier`](src/main/java/de/wiesler/Classifier.java) | Bucket classification and batching. | 40 | 31 | 9 |
| [`Cleanup`](src/main/java/de/wiesler/Cleanup.java) | Cleanup after permutation. | 6 | 3 | 3 |
| [`Constants`](src/main/java/de/wiesler/Constants.java) | Bucket/log constants and integer helpers. | 2 | 2 | 0 |
| [`Functions`](src/main/java/de/wiesler/Functions.java) | Slice utilities and sortedness predicates. | 18 | 16 | 2 |
| [`Increment`](src/main/java/de/wiesler/Increment.java) | Result pair for pointer increment operations. | 1 | 1 | 0 |
| [`Partition`](src/main/java/de/wiesler/Partition.java) | In-place bucket partitioning phase. | 3 | 3 | 0 |
| [`PartitionResult`](src/main/java/de/wiesler/PartitionResult.java) | Result metadata for partitioning. | 1 | 1 | 0 |
| [`Permute`](src/main/java/de/wiesler/Permute.java) | Block permutation machinery. | 5 | 1 | 4 |
| [`SampleParameters`](src/main/java/de/wiesler/SampleParameters.java) | Sampling parameters derived from input length. | 7 | 5 | 2 |
| [`Sorter`](src/main/java/de/wiesler/Sorter.java) | Top-level sorting entry points and sample sort. | 45 | 22 | 23 |
| [`Storage`](src/main/java/de/wiesler/Storage.java) | Reusable working arrays for the int variant. | 3 | 3 | 0 |
| [`Tree`](src/main/java/de/wiesler/Tree.java) | Binary classifier tree over sorted splitters. | 23 | 10 | 13 |
| **Total** | | **230** | **168** | **62** |

The 230 contracts consist of 54 `normal_behavior` operation contracts, 106
`model_behavior` operation contracts, 41 accessible clauses, and 29 block
contracts. The 311 `.proof` files cover 168 distinct contracts (136 contracts
have proof files in both proof directories). Of the 62 contracts without a
proof file, 29 are block contracts that are checked inline inside their
enclosing contracts; the remaining 33 non-block contracts still need explicit
proofs. A present proof file does not by itself establish the verification
goal above: it also has to replay closed with the overflow-aware settings.

### Proof settings status

At present, not all checked-in proofs satisfy the overflow-aware goal:
248 proof files use `intRules:javaSemantics`, 58 still use the legacy
`arithmeticSemanticsIgnoringOF`, and 5 use `arithmeticSemanticsCheckingOF`.
Constructor proofs use `finalFields:onHeap`; method proofs use
`finalFields:immutable`.

A direct `key-cli replay` run over all 311 proof files currently closes 170
proofs (131 of 149 in `src/main/key`, 39 of 162 in `src/main/key-overflow`);
the other 141 do not replay against the unified source and still need to be
updated.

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

To run the complete proof replay check, invoke
```
make check
```
This may take some time (possible hours).  The CI workflow splits the same
`keycitool` checks into four shards (`methods`, `constructors`,
`overflow-methods`, and `overflow-constructors`).

You find the respective KeY jars in the directory [`tools`](tools):
`key-cli-3.1.0-dev.jar` and `key-citool-1.7.0-mini.jar`.  The
[`Makefile`](Makefile) shows how to invoke the headless checker
(`io.github.wadoon.keycitool.CheckerKt`) for the normal and overflow
proofs.  Individual contracts can be inspected and replayed directly with
`key-cli`, for example `java -jar tools/key-cli-3.1.0-dev.jar list
src/main/key/project.key`, `... replay <proof-file>.proof`, or `... prove
<load-file>.key`.  Note that the interactive KeY GUI is not bundled here;
use an external KeY 3.1.0 installation to inspect proofs interactively.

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

* The overflow proofs have been conducted after the other proofs. Their
  specifications have been merged into the single annotated source tree
  under [`src/main/java`](src/main/java), keeping the stronger non-free
  clauses where both versions existed. The proof sets remain in
  [`src/main/key`](src/main/key) and
  [`src/main/key-overflow`](src/main/key-overflow) and are run by the
  `check`, `run` and `overflow-run` targets.
  Both normal and overflow checks use the same KeY 3.1.0 CLI jar
  [`key-cli-3.1.0-dev.jar`](tools/key-cli-3.1.0-dev.jar); no separate
  overflow binary is required.
  
* The additional functional lemmas for `Tree` (such as the `pi` and
  binary-search invariants) are located in the overflow proof directory.

* To run proofs in
  [`contracts/constructors.txt`](contracts/constructors.txt) the
  `no_state` modifier on `BucketPointers::bucketStart` and
  `BucketPointers::bucketSize` has to be removed. Both methods are
  only `no_state` when using the final heap which has a soundness
  problem with constructors. There is currently no nicer way to do
  this in KeY automatically. The Makefile takes care of this
  adaptation.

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
