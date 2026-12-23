# Remaining proof work on `unify-src`

Scope rule: only contracts that `main` proved (a proof file exists on `main`). Contracts without a proof on `main` are out of scope.

Hints: `tools/proof-hints/` holds the user interactions mined from the `main` proof of each contract (cuts, quantifier instantiations, contract/dependency applications).

## In scope (63)

| class | contract | kind | unify-src now | hints |
|---|---|---|---|---|
| BucketPointers | `BucketPointers::elementsToReadOfBucketBlockClassified(Classifier,[I,int,int,int)` | accessible clause | ❌ open (proof stale) | 0 file(s) |
| BucketPointers | `BucketPointers::elementsToReadOfBucketCountClassEq(Classifier,[I,int,int,int,int)` | accessible clause | ❌ open (proof stale) | 0 file(s) |
| BucketPointers | `BucketPointers::elementsToReadOfBucketCountElement([I,int,int,int,int)` | accessible clause | ❌ open (proof stale) | 0 file(s) |
| BucketPointers | `BucketPointers::writtenElementsOfBucketClassified(Classifier,[I,int,int,[I,int)` | accessible clause | ❌ open (proof stale) | 0 file(s) |
| BucketPointers | `BucketPointers::writtenElementsOfBucketCountElement([I,int,int,[I,int,int)` | accessible clause | ❌ no proof | 0 file(s) |
| Buffers | `Buffers::isClassifiedWith(Classifier)` | accessible clause | ❌ open (proof stale) | 0 file(s) |
| Classifier | `Classifier::allElementsCounted([I,int,int,[I)` | accessible clause | ❌ open (proof stale) | 0 file(s) |
| Classifier | `Classifier::classify(int)` | accessible clause | ❌ no proof | 0 file(s) |
| Classifier | `Classifier::countClassOfSliceEq([I,int,int,int)` | accessible clause | ❌ open (proof stale) | 0 file(s) |
| Classifier | `Classifier::isClassOfSlice([I,int,int,int)` | accessible clause | ❌ no proof | 0 file(s) |
| Classifier | `Classifier::isClassifiedBlock([I,int,int)` | accessible clause | ❌ no proof | 0 file(s) |
| Classifier | `Classifier::isClassifiedBlocksRange([I,int,int)` | accessible clause | ❌ no proof | 0 file(s) |
| Cleanup | `Cleanup::cleanedUpSlice([I,int,int,int,int,Classifier,int)` | accessible clause | ❌ open (proof stale) | 0 file(s) |
| Sorter | `Sorter::allBucketsInRangeSorted([I,int,int,[I,int,int,int)` | accessible clause | ❌ no proof | 0 file(s) |
| Sorter | `Sorter::allBucketsPartitioned([I,int,int,[I,int)` | accessible clause | ❌ no proof | 0 file(s) |
| Sorter | `Sorter::equalityBucketsInRange([I,int,int,[I,int,int,int)` | accessible clause | ❌ no proof | 0 file(s) |
| Sorter | `Sorter::isBucketPartitioned([I,int,int,int,int)` | accessible clause | ❌ no proof | 0 file(s) |
| Sorter | `Sorter::smallBucketIsSorted([I,int,int,int,int)` | accessible clause | ❌ no proof | 0 file(s) |
| Sorter | `Sorter::smallBucketsInRangeSorted([I,int,int,[I,int,int,int)` | accessible clause | ❌ no proof | 0 file(s) |
| BucketPointers | `BucketPointers::alignedBoundariesKeepEnoughSpace(int,int)` | model operation contract | ❌ open (proof stale) | 0 file(s) |
| BucketPointers | `BucketPointers::bucketSize(int)` | model operation contract | ❌ open (proof stale) | 0 file(s) |
| BucketPointers | `BucketPointers::bucketStart(int)` | model operation contract | ❌ open (proof stale) | 0 file(s) |
| BucketPointers | `BucketPointers::disjointBucketsAreaLemma([I,int,int,int,int,int)` | model operation contract | ❌ open (proof stale) | 0 file(s) |
| BucketPointers | `BucketPointers::disjointBucketsLemma(int)` | model operation contract | ❌ open (proof stale) | 0 file(s) |
| BucketPointers | `BucketPointers::elementsToReadCountClassEq(Classifier,[I,int,int,int)` | model operation contract | ❌ open (proof stale) | 0 file(s) |
| BucketPointers | `BucketPointers::elementsToReadCountClassEqSplitBucket(Classifier,[I,int,int,int,int,boolean)` | model operation contract | ❌ open (proof stale) | 0 file(s) |
| BucketPointers | `BucketPointers::elementsToReadCountElementSplitBucket([I,int,int,int,int,boolean)` | model operation contract | ❌ open (proof stale) | 0 file(s) |
| BucketPointers | `BucketPointers::initialReadAreasBlockClassified(Classifier,[I,int,int)` | model operation contract | ❌ open (proof stale) | 0 file(s) |
| BucketPointers | `BucketPointers::initialReadAreasCount([I,int,int)` | model operation contract | ❌ open (proof stale) | 0 file(s) |
| BucketPointers | `BucketPointers::initialReadAreasCountBucketElements(Classifier,[I,int,int)` | model operation contract | ❌ open (proof stale) | 0 file(s) |
| BucketPointers | `BucketPointers::initialReadAreasCountBucketElementsLemma(Classifier,[I,int,int)` | model operation contract | ❌ open (proof stale) | 0 file(s) |
| BucketPointers | `BucketPointers::initialReadAreasCountLemma([I,int,int)` | model operation contract | ❌ open (proof stale) | 0 file(s) |
| BucketPointers | `BucketPointers::overflowBucketUniqueLemma(int,int,int)` | model operation contract | ❌ open (proof stale) | 0 file(s) |
| BucketPointers | `BucketPointers::writtenElementsCountElementSplitBucket([I,int,int,[I,int)` | model operation contract | ❌ open (proof stale) | 0 file(s) |
| Classifier | `Classifier::classOf(int)` | model operation contract | ⚠️ closed, legacy settings (not counted) | 0 file(s) |
| Classifier | `Classifier::classOfClassifiedBlockFromFirst([I,int,int,int)` | model operation contract | ❌ open (proof stale) | 0 file(s) |
| Classifier | `Classifier::classOfFirstSplitters()` | model operation contract | ❌ open (proof stale) | 0 file(s) |
| Classifier | `Classifier::countClassOfSliceEqLemma([I,int,int,int)` | model operation contract | ❌ open (proof stale) | 0 file(s) |
| Classifier | `Classifier::isClassOfSliceCopy([I,int,[I,int,int,int)` | model operation contract | ❌ open (proof stale) | 0 file(s) |
| Classifier | `Classifier::isClassOfSliceSplit([I,int,int,int,int)` | model operation contract | ⚠️ closed, legacy settings (not counted) | 0 file(s) |
| Classifier | `Classifier::isClassifiedBlocksRangeSplit([I,int,int,int)` | model operation contract | ❌ open (proof stale) | 0 file(s) |
| Sorter | `Sorter::allBucketsPartitionedLemma(Classifier,[I,int,int,[I)` | model operation contract | ❌ open (proof stale) | 0 file(s) |
| Sorter | `Sorter::equalityBucketsLemma(Classifier,[I,int,int,[I)` | model operation contract | ❌ open (proof stale) | 0 file(s) |
| Sorter | `Sorter::nonEmptyBucketsLemma(Classifier,[I,int,int,[I)` | model operation contract | ❌ open (proof stale) | 0 file(s) |
| Tree | `Tree::classOfFirstSplitters()` | model operation contract | ❌ open (proof stale) | 0 file(s) |
| BucketPointers | `BucketPointers::BucketPointers([I,int,int,[I)` | normal operation contract | ❌ no proof | 0 file(s) |
| BucketPointers | `BucketPointers::decrement_read(int)` | normal operation contract | ❌ open (proof stale) | 0 file(s) |
| BucketPointers | `BucketPointers::increment_write(int)` | normal operation contract | ❌ no proof | 0 file(s) |
| Buffers | `Buffers::push(int,int)` | normal operation contract | ❌ open (proof stale) | 0 file(s) |
| Classifier | `Classifier::classify(int)` | normal operation contract | ❌ open (proof stale) | 0 file(s) |
| Classifier | `Classifier::classify_all([I,int,int,[I)` | normal operation contract | ❌ no proof | 0 file(s) |
| Classifier | `Classifier::finish_batch([I,[I,int,int,int,int,[I,Buffers)` | normal operation contract | ❌ open (proof stale) | 0 file(s) |
| Classifier | `Classifier::from_sorted_samples([I,[I,int,int)` | normal operation contract | ❌ no proof | 0 file(s) |
| Functions | `Functions::copy_nonoverlapping([I,int,[I,int,int)` | normal operation contract | ❌ no proof | 0 file(s) |
| Functions | `Functions::copy_unique([I,int,int,int,int,[I)` | normal operation contract | ❌ no proof | 0 file(s) |
| Permute | `Permute::permute([I,int,int,Classifier,BucketPointers,[I,[I,[I)` | normal operation contract | ❌ no proof | 0 file(s) |
| Permute | `Permute::place_block(int,[I,int,int,Classifier,BucketPointers,[I,[I,[I)` | normal operation contract | ❌ no proof | 0 file(s) |
| Permute | `Permute::swap_block(int,[I,int,int,Classifier,BucketPointers,[I,[I,[I)` | normal operation contract | ❌ no proof | 0 file(s) |
| SampleParameters | `SampleParameters::SampleParameters(int)` | normal operation contract | ❌ open (proof stale) | 0 file(s) |
| Sorter | `Sorter::fallback_sort([I,int,int)` | normal operation contract | ❌ open (proof stale) | 0 file(s) |
| Sorter | `Sorter::partition([I,int,int,[I,Storage)` | normal operation contract | ❌ no proof | 0 file(s) |
| Tree | `Tree::Tree([I,[I,int)` | normal operation contract | ❌ no proof | 0 file(s) |
| Tree | `Tree::classify_all([I,int,int,[I)` | normal operation contract | ❌ no proof | 0 file(s) |

## Out of scope: no proof on `main` (3)

| class | contract | kind |
|---|---|---|
| Tree | `Tree::classify(int)` | accessible clause |
| Functions | `Functions::isSortedSeqTransitive(\seq)` | model operation contract |
| Tree | `Tree::build(int,[I,int,int)` | normal operation contract |
