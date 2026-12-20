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

### Current proof status

`key-citool` reports both contracts excluded via `--forbid-contract` and
contracts without a matching proof file (skipped under `--no-auto-mode`)
as `ignored`.  The current status is:

| Target | Closed | Ignored | Failure | Error |
|---|---:|---:|---:|---:|
| `check-methods` | 141 | 70 | 0 | 0 |
| `check-overflow-methods` | 26 | 25 | 0 | 0 |
| `check-constructors` | 6 | 4 | 0 | 0 |
| `check-overflow-constructors` | 7 | 3 | 0 | 0 |

For `check-methods`, the 70 ignored obligations consist of 34 explicitly
excluded contracts (22 inline block contracts, 10 constructors checked
by the constructor targets, and 2 `no_state` model contracts) and 36
obligations skipped because no proof file exists under `src/main/key`.
Of those 36, 12 have overflow proofs only and 24 currently have no proof
file anywhere in the repository.  In addition, 3 constructor obligations
(`BucketPointers::BucketPointers`, `Tree::Tree`, and `Tree::build`) have
no proof file, and 4 overflow obligations have only normal proofs
(`BucketPointers::decrement_read`, `Classifier::classify`,
`Cleanup::cleanup`, and `Sorter::fallback_sort`).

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
