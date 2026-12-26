package de.wiesler;

/*@ spec_java_math @*/
public final class BucketPointers {
    // 2 * n integer (read, write)
    private /*@ spec_public @*/ final int[] buffer;

    //@ ghost final int num_buckets;
    //@ ghost final \seq bucket_starts;
    //@ ghost final int first_empty_position;

    //@ public instance invariant 0 <= this.num_buckets <= Constants.MAX_BUCKETS && 0 <= 2 * this.num_buckets <= this.buffer.length;
    //@ public instance invariant 0 <= this.first_empty_position <= (int) this.bucket_starts[num_buckets] <= Buffers.MAX_LEN && Buffers.isBlockAligned(this.first_empty_position);
    //@ public instance invariant this.bucket_starts.length == this.num_buckets + 1;
    //@ public instance invariant (int) this.bucket_starts[0] == 0 && Functions.isSortedSeqTransitive(this.bucket_starts);
    //@ public instance invariant (\forall int b; 0 <= b < this.num_buckets; this.isValidBucketPointer(b));
    //@ accessible \inv: this.buffer[*];

    /*@ model_behaviour
      @     requires true;
      @ accessible this.buffer[2 * bucket], this.buffer[2 * bucket + 1];
      @ model boolean isValidBucketPointer(int bucket) {
      @     return 0 <= this.bucketStart(bucket) && this.bucketStart(bucket + 1) <= Buffers.MAX_LEN &&
      @         this.bucketStart(bucket) <= this.buffer[2 * bucket] <= this.bucketStart(bucket + 1) &&
      @         this.bucketStart(bucket) <= this.buffer[2 * bucket + 1] <= this.bucketStart(bucket + 1) &&
      @         (this.bucketStart(bucket) == this.buffer[2 * bucket] || this.buffer[2 * bucket] <= this.first_empty_position) &&
      @         Buffers.isBlockAligned(this.buffer[2 * bucket]) &&
      @         Buffers.isBlockAligned(this.buffer[2 * bucket + 1]);
      @ }
      @*/

    /*@ public model_behaviour
      @ requires 0 <= bucket <= this.num_buckets;
      @ requires \invariant_for(this);
      @
      @ ensures 0 <= \result <= this.bucketStart(this.num_buckets) <= Buffers.MAX_LEN;
      @ ensures Buffers.isBlockAligned(\result);
      @ ensures bucket < this.num_buckets ==> \result <= this.bucketStart(bucket + 1);
      @ ensures 0 < bucket <= this.num_buckets ==> this.bucketStart(bucket - 1) <= \result;
      @ ensures bucket == this.num_buckets ==> this.first_empty_position <= \result;
      @
      @ // final only no_state
      @ model no_state int bucketStart(int bucket) {
      @     return Buffers.blockAligned((int) this.bucket_starts[bucket]);
      @ }
      @*/

    /*@ public model_behaviour
      @ requires 0 <= bucket < this.num_buckets;
      @ requires \invariant_for(this);
      @
      @ ensures \result >= 0;
      @ ensures Buffers.isBlockAligned(\result);
      @
      @ // final only no_state
      @ model no_state int bucketSize(int bucket) {
      @     return this.bucketStart(bucket + 1) - this.bucketStart(bucket);
      @ }
      @*/

    /*@ public model_behaviour
      @ requires 0 <= bucket < this.num_buckets;
      @
      @ ensures 0 <= this.bucketStart(bucket) <= \result <= this.bucketStart(bucket + 1) <= this.bucketStart(this.num_buckets);
      @ ensures \result <= this.first_empty_position || \result == this.bucketStart(bucket);
      @ ensures this.first_empty_position <= this.bucketStart(this.num_buckets);
      @ ensures Buffers.isBlockAligned(\result);
      @
      @ accessible this.buffer[2 * bucket];
      @ model int lastReadOf(int bucket) {
      @     return this.buffer[2 * bucket];
      @ }
      @*/

    /*@ public model_behaviour
      @ requires 0 <= bucket < this.num_buckets;
      @
      @ ensures 0 <= this.bucketStart(bucket) <= \result <= this.bucketStart(bucket + 1) <= this.bucketStart(this.num_buckets);
      @ ensures Buffers.isBlockAligned(\result);
      @
      @ accessible this.buffer[2 * bucket + 1];
      @ model int nextWriteOf(int bucket) {
      @     return this.buffer[2 * bucket + 1];
      @ }
      @*/

    /*@ public model_behaviour
      @ requires 0 <= bucket < this.num_buckets;
      @
      @ accessible this.buffer[2 * bucket + 1];
      @ model int writtenCountOfBucket(int bucket) {
      @     return this.nextWriteOf(bucket) - this.bucketStart(bucket);
      @ }
      @*/

    /*@ public model_behaviour
      @ requires 0 <= bucket < this.num_buckets;
      @
      @ accessible this.buffer[2 * bucket + 1];
      @ model int remainingWriteCountOfBucket(int bucket) {
      @     return this.bucketStart(bucket + 1) - this.nextWriteOf(bucket);
      @ }
      @*/

    /*@ public model_behaviour
      @ requires 0 <= bucket < this.num_buckets;
      @
      @ ensures \result >= 0;
      @ ensures Buffers.isBlockAligned(\result);
      @
      @ accessible this.buffer[2 * bucket], this.buffer[2 * bucket + 1];
      @ model int toReadCountOfBucket(int bucket) {
      @     return this.nextWriteOf(bucket) < this.lastReadOf(bucket) ? this.lastReadOf(bucket) - this.nextWriteOf(bucket) : 0;
      @ }
      @*/

    /*@ public model_behaviour
      @ requires 0 <= bucket < this.num_buckets;
      @ requires overflow.length == Buffers.BUFFER_SIZE;
      @ requires \invariant_for(classifier);
      @ requires 0 <= begin;
      @ requires (\bigint) begin + this.bucketStart(this.num_buckets) <= Integer.MAX_VALUE;
      @
      @ accessible values[begin + this.bucketStart(bucket) .. begin + this.nextWriteOf(bucket) - 1], overflow[*], this.buffer[2 * bucket + 1], classifier.sorted_splitters[*], classifier.tree.tree[*];
      @ model boolean writtenElementsOfBucketClassified(Classifier classifier, int[] values, int begin, int end, int[] overflow, int bucket) {
      @     return end - begin < this.nextWriteOf(bucket) && Buffers.BUFFER_SIZE <= this.writtenCountOfBucket(bucket) ?
      @         classifier.isClassOfSlice(values, begin + this.bucketStart(bucket), begin + this.nextWriteOf(bucket) - Buffers.BUFFER_SIZE, bucket) &&
      @             classifier.isClassOfSlice(overflow, 0, Buffers.BUFFER_SIZE, bucket) :
      @         classifier.isClassOfSlice(values, begin + this.bucketStart(bucket), begin + this.nextWriteOf(bucket), bucket);
      @ }
      @*/

    /*@ public model_behaviour
      @ requires 0 <= bucket < this.num_buckets;
      @ requires \invariant_for(classifier);
      @ requires 0 <= begin;
      @ requires (\bigint) begin + this.bucketStart(this.num_buckets) <= Integer.MAX_VALUE;
      @
      @ accessible values[begin + this.nextWriteOf(bucket) .. begin + this.lastReadOf(bucket) - 1], this.buffer[2 * bucket..2 * bucket + 1], classifier.sorted_splitters[*], classifier.tree.tree[*];
      @ model boolean elementsToReadOfBucketBlockClassified(Classifier classifier, int[] values, int begin, int end, int bucket) {
      @     return this.nextWriteOf(bucket) < this.lastReadOf(bucket) ==> classifier.isClassifiedBlocksRange(values, begin + this.nextWriteOf(bucket), begin + this.lastReadOf(bucket));
      @ }
      @*/

    /*@ public model_behaviour
      @ requires 0 <= bucket < this.num_buckets;
      @ requires overflow.length == Buffers.BUFFER_SIZE;
      @ requires 0 <= begin;
      @ requires (\bigint) begin + this.bucketStart(this.num_buckets) <= Integer.MAX_VALUE;
      @
      @ accessible values[begin + this.bucketStart(bucket) .. begin + this.nextWriteOf(bucket) - 1], overflow[*], this.buffer[2 * bucket + 1];
      @ model int writtenElementsOfBucketCountElement(int[] values, int begin, int end, int[] overflow, int bucket, int element) {
      @     return end - begin < this.nextWriteOf(bucket) && Buffers.BUFFER_SIZE <= this.writtenCountOfBucket(bucket) ?
      @         Functions.countElement(values, begin + this.bucketStart(bucket), begin + this.nextWriteOf(bucket) - Buffers.BUFFER_SIZE, element) +
      @             Functions.countElement(overflow, 0, Buffers.BUFFER_SIZE, element) :
      @         Functions.countElement(values, begin + this.bucketStart(bucket), begin + this.nextWriteOf(bucket), element);
      @ }
      @*/

    /*@ public model_behaviour
      @ requires 0 <= bucket < this.num_buckets;
      @
      @ accessible values[begin + this.nextWriteOf(bucket) .. begin + this.lastReadOf(bucket) - 1], this.buffer[2 * bucket..2 * bucket + 1];
      @ model int elementsToReadOfBucketCountElement(int[] values, int begin, int end, int bucket, int element) {
      @     return Functions.countElement(values, begin + this.nextWriteOf(bucket), begin + this.lastReadOf(bucket), element);
      @ }
      @*/

    /*@ model_behaviour
      @ requires 0 <= begin <= end <= values.length;
      @ requires overflow.length == Buffers.BUFFER_SIZE;
      @
      @ model int countElement(int[] values, int begin, int end, int[] overflow, int element) {
      @     return this.elementsToReadCountElement(values, begin, end, element) +
      @         this.writtenElementsCountElement(values, begin, end, overflow, element);
      @ }
      @*/

    /*@ model_behaviour
      @ requires overflow.length == Buffers.BUFFER_SIZE;
      @
      @ model int writtenElementsCountElement(int[] values, int begin, int end, int[] overflow, int element) {
      @     return (\sum int b; 0 <= b < this.num_buckets;
      @         this.writtenElementsOfBucketCountElement(values, begin, end, overflow, b, element)
      @     );
      @ }
      @*/

    /*@ public model_behaviour
      @ requires 0 <= split_bucket < this.num_buckets;
      @ requires begin + this.bucketStart(split_bucket) <= begin + this.nextWriteOf(split_bucket) - Buffers.BUFFER_SIZE <= begin + this.nextWriteOf(split_bucket);
      @ ensures \result;
      @ model boolean writtenElementsCountElementSplitBucket(int[] values, int begin, int end, int[] overflow, int split_bucket) {
      @     return (\forall int element; true;
      @         this.writtenElementsCountElement(values, begin, end, overflow, element) ==
      @             (\sum int b; 0 <= b < this.num_buckets;
      @                 (b == split_bucket) ?
      @                     Functions.countElement(values, begin + this.bucketStart(split_bucket), begin + this.nextWriteOf(split_bucket) - Buffers.BUFFER_SIZE, element) :
      @                     this.writtenElementsOfBucketCountElement(values, begin, end, overflow, b, element)
      @             ) +
      @             (end - begin < this.nextWriteOf(split_bucket) && Buffers.BUFFER_SIZE <= this.writtenCountOfBucket(split_bucket) ?
      @                 Functions.countElement(overflow, 0, Buffers.BUFFER_SIZE, element) :
      @                 Functions.countElement(values, begin + this.nextWriteOf(split_bucket) - Buffers.BUFFER_SIZE, begin + this.nextWriteOf(split_bucket), element))
      @     );
      @ }
      @*/

    /*@ model_behaviour
      @ requires true;
      @
      @ model int elementsToReadCountElement(int[] values, int begin, int end, int element) {
      @     return (\sum int b; 0 <= b < this.num_buckets;
      @         this.elementsToReadOfBucketCountElement(values, begin, end, b, element)
      @     );
      @ }
      @*/

    /*@ public model_behaviour
      @ requires 0 <= split_bucket < this.num_buckets;
      @ requires begin + this.nextWriteOf(split_bucket) <= mid <= begin + this.lastReadOf(split_bucket);
      @ ensures \result;
      @ model boolean elementsToReadCountElementSplitBucket(int[] values, int begin, int mid, int end, int split_bucket, boolean pullout_first) {
      @     return (\forall int element; true;
      @         this.elementsToReadCountElement(values, begin, end, element) ==
      @             (\sum int b; 0 <= b < this.num_buckets; (b == split_bucket) ?
      @                 (pullout_first ?
      @                     Functions.countElement(values, mid, begin + this.lastReadOf(b), element) :
      @                     Functions.countElement(values, begin + this.nextWriteOf(b), mid, element)
      @                 ) :
      @                 this.elementsToReadOfBucketCountElement(values, begin, end, b, element)) +
      @             (pullout_first ?
      @                 Functions.countElement(values, begin + this.nextWriteOf(split_bucket), mid, element) :
      @                 Functions.countElement(values, mid, begin + this.lastReadOf(split_bucket), element)
      @             )
      @     );
      @ }
      @*/

    /*@ public model_behaviour
      @ requires 0 <= bucket < this.num_buckets;
      @ requires 0 <= begin <= end <= values.length;
      @ requires this.num_buckets == classifier.num_buckets;
      @ requires \invariant_for(classifier);
      @ ensures \result >= 0;
      @ accessible values[begin + this.nextWriteOf(bucket) .. begin + this.lastReadOf(bucket) - 1], this.buffer[2 * bucket..2 * bucket + 1], classifier.sorted_splitters[*], classifier.tree.tree[*];
      @ model int elementsToReadOfBucketCountClassEq(Classifier classifier, int[] values, int begin, int end, int bucket, int cls) {
      @     return classifier.countClassOfSliceEq(values, begin + this.nextWriteOf(bucket), begin + this.lastReadOf(bucket), cls);
      @ }
      @*/

    /*@ public model_behaviour
      @ requires 0 <= b < this.num_buckets;
      @ requires 0 <= begin <= end <= values.length;
      @ requires this.num_buckets == classifier.num_buckets;
      @ requires \invariant_for(classifier);
      @ requires (\bigint) begin + this.bucketStart(this.num_buckets) <= Integer.MAX_VALUE;
      @ ensures \result;
      @ // each bucket contributes at most its size
      @ model boolean elementsToReadOfBucketCountClassEqBounds(Classifier classifier, int[] values, int begin, int end, int b, int cls) {
      @     return 0 <= this.elementsToReadOfBucketCountClassEq(classifier, values, begin, end, b, cls) &&
      @         (\bigint) this.elementsToReadOfBucketCountClassEq(classifier, values, begin, end, b, cls) <= (\bigint) this.bucketStart(b + 1) - this.bucketStart(b);
      @ }
      @*/

    /*@ public model_behaviour
      @ requires 0 <= begin <= end <= values.length;
      @ requires this.num_buckets == classifier.num_buckets;
      @ requires \invariant_for(classifier);
      @ requires (\bigint) begin + this.bucketStart(this.num_buckets) <= Integer.MAX_VALUE;
      @ ensures \result;
      @ // the sum over the first k buckets is bounded by the start of bucket k, hence never overflows
      @ model boolean elementsToReadCountClassEqBounded(Classifier classifier, int[] values, int begin, int end, int cls) {
      @     return (\forall int k; 0 <= k <= this.num_buckets;
      @         0 <= (\sum int b; 0 <= b < k; (\bigint) this.elementsToReadOfBucketCountClassEq(classifier, values, begin, end, b, cls)) &&
      @         (\sum int b; 0 <= b < k; (\bigint) this.elementsToReadOfBucketCountClassEq(classifier, values, begin, end, b, cls)) <= this.bucketStart(k));
      @ }
      @*/

    /*@ public model_behaviour
      @ requires 0 <= bucket < this.num_buckets;
      @ requires 0 <= begin <= end <= values.length;
      @ requires this.num_buckets == classifier.num_buckets;
      @ requires \invariant_for(classifier);
      @ // the sum of the per-bucket counts must not overflow: it is bounded by bucketStart(num_buckets)
      @ // (elementsToReadCountClassEqBounded), which needs this bound on begin
      @ requires (\bigint) begin + this.bucketStart(this.num_buckets) <= Integer.MAX_VALUE;
      @ ensures \result >= 0;
      @ model int elementsToReadCountClassEq(Classifier classifier, int[] values, int begin, int end, int bucket) {
      @     return (\sum int b; 0 <= b < this.num_buckets;
      @         this.elementsToReadOfBucketCountClassEq(classifier, values, begin, end, b, bucket)
      @     );
      @ }
      @*/

    /*@ public model_behaviour
      @ requires 0 <= begin <= end <= values.length;
      @ requires (int) this.bucket_starts[this.num_buckets] == end - begin;
      @ requires values.length <= Buffers.MAX_LEN;
      @ requires \invariant_for(this);
      @ ensures \result;
      @ // blockAligned adds at most BUFFER_SIZE - 1, and values.length <= MAX_LEN = MAX_INT - BUFFER_SIZE + 1
      @ model boolean beginPlusBucketStartBounded(int[] values, int begin, int end) {
      @     return (\bigint) begin + this.bucketStart(this.num_buckets) <= Integer.MAX_VALUE;
      @ }
      @*/

    /*@ public model_behaviour
      @ requires 0 <= begin <= end <= values.length;
      @ requires 0 <= bucket <= this.num_buckets;
      @ requires (int) this.bucket_starts[bucket] == end - begin;
      @ requires this != null;
      @ ensures \result;
      @ model boolean bucketStartNumBucketsEq(int[] values, int begin, int end, int bucket) {
      @     return this.bucketStart(bucket) == Buffers.blockAligned(end - begin);
      @ }
      @*/

    /*@ public model_behaviour
      @ requires 0 <= bucket < this.num_buckets;
      @ requires this != null;
      @ requires this.buffer != null;
      @ requires \invariant_for(this);
      @ ensures \result;
      @ model boolean writtenCountNonneg(int bucket) {
      @     return 0 <= this.writtenCountOfBucket(bucket);
      @ }
      @*/

    /*@ public model_behaviour
      @ requires 0 <= bucket < this.num_buckets;
      @ requires this != null;
      @ requires this.buffer != null;
      @ requires \invariant_for(this);
      @ ensures \result;
      @ model boolean writtenCountLeSize(int bucket) {
      @     return this.writtenCountOfBucket(bucket) <= this.bucketSize(bucket);
      @ }
      @*/

    /*@ public model_behaviour
      @ requires 0 <= bucket < this.num_buckets;
      @ requires \invariant_for(this);
      @ ensures \result;
      @ model boolean bucketSizeLeMaxLemma(int bucket) {
      @     return this.bucketSize(bucket) <= Buffers.MAX_LEN;
      @ }
      @*/

    /*@ public model_behaviour
      @ requires begin <= mid <= end;
      @ ensures \result;
      @ // splitting a slice splits its class count (like Functions.countElementSplit)
      @ model boolean countClassOfSliceEqSplit(Classifier classifier, int[] values, int begin, int mid, int end, int cls) {
      @     return (\bigint) classifier.countClassOfSliceEq(values, begin, end, cls) ==
      @         (\bigint) classifier.countClassOfSliceEq(values, begin, mid, cls) + (\bigint) classifier.countClassOfSliceEq(values, mid, end, cls);
      @ }
      @*/

    /*@ public model_behaviour
      @ requires 0 <= split_bucket < this.num_buckets;
      @ requires this.num_buckets == classifier.num_buckets;
      @ requires begin + this.nextWriteOf(split_bucket) <= mid <= begin + this.lastReadOf(split_bucket);
      @ ensures \result;
      @ model boolean elementsToReadCountClassEqSplitBucket(Classifier classifier, int[] values, int begin, int mid, int end, int split_bucket, boolean pullout_first) {
      @     return (\forall int bucket; 0 <= bucket < this.num_buckets;
      @         this.elementsToReadCountClassEq(classifier, values, begin, end, bucket) ==
      @             (\sum int b; 0 <= b < this.num_buckets; (b == split_bucket) ?
      @                 (pullout_first ?
      @                     classifier.countClassOfSliceEq(values, mid, begin + this.lastReadOf(b), bucket) :
      @                     classifier.countClassOfSliceEq(values, begin + this.nextWriteOf(b), mid, bucket)
      @                 ) :
      @                 this.elementsToReadOfBucketCountClassEq(classifier, values, begin, end, b, bucket)) +
      @             (pullout_first ?
      @                 classifier.countClassOfSliceEq(values, begin + this.nextWriteOf(split_bucket), mid, bucket) :
      @                 classifier.countClassOfSliceEq(values, mid, begin + this.lastReadOf(split_bucket), bucket)
      @             )
      @     );
      @ }
      @*/

    /*@ public model_behaviour
      @ requires 0 <= value <= Buffers.MAX_LEN;
      @ ensures \result;
      @ // blockAligned is an int-typed bitwise and, so its value is in int range (its free contract does not say so)
      @ static model no_state boolean blockAlignedInRange(int value) {
      @     return \dl_inInt(Buffers.blockAligned(value));
      @ }
      @*/

    /*@ public model_behaviour
      @ requires 0 <= x <= y <= Buffers.MAX_LEN;
      @ ensures \result;
      @ static model no_state boolean blockAlignedMonotone(int x, int y) {
      @     return Buffers.blockAligned(x) <= Buffers.blockAligned(y);
      @ }
      @*/

    /*@ public model_behaviour
      @ requires 0 <= value <= Buffers.MAX_LEN;
      @ ensures \result;
      @ static model no_state boolean blockAlignedMax(int value) {
      @     return Buffers.blockAligned(value) <= Buffers.MAX_LEN;
      @ }
      @*/

    /*@ public model_behaviour
      @ requires 0 <= value <= Buffers.MAX_LEN;
      @ ensures \result;
      @ static model no_state boolean blockAlignedIsAligned(int value) {
      @     return Buffers.isBlockAligned(Buffers.blockAligned(value));
      @ }
      @*/

    /*@ public model_behaviour
      @ requires 0 <= value <= Buffers.MAX_LEN;
      @ ensures \result;
      @ static model no_state boolean blockAlignedNonneg(int value) {
      @     return 0 <= Buffers.blockAligned(value);
      @ }
      @*/

    /*@ public model_behaviour
      @ requires 0 <= low <= high <= Buffers.MAX_LEN;
      @ ensures \result;
      @ static model no_state boolean subJintNonneg(int low, int high) {
      @     return 0 <= high - low;
      @ }
      @*/

    /*@ public model_behaviour
      @ requires 0 <= low <= high <= Buffers.MAX_LEN;
      @ requires Buffers.isBlockAligned(low) && Buffers.isBlockAligned(high);
      @ ensures \result;
      @ static model no_state boolean subJintAligned(int low, int high) {
      @     return Buffers.isBlockAligned(high - low);
      @ }
      @*/

    /*@ public model_behaviour
      @ requires 0 <= base;
      @ requires 0 <= low && low <= high;
      @ requires (\bigint) base + high <= Integer.MAX_VALUE;
      @ ensures \result;
      @ static model no_state boolean offsetDiffCancel(int base, int low, int high) {
      @     return (base + high) - (base + low) == high - low;
      @ }
      @*/

    /*@ public model_behaviour
      @ requires 0 <= base;
      @ requires 0 <= high;
      @ requires (\bigint) base + high <= Integer.MAX_VALUE;
      @ ensures \result;
      @ static model no_state boolean offsetSubCancel(int base, int high) {
      @     return (base + high) - base == high;
      @ }
      @*/

    /*@ public model_behaviour
      @ requires true;
      @ ensures \result;
      @ static model no_state boolean moduloAddInt(int a, int b) {
      @     return (a + b) == (a + 0) + b;
      @ }
      @*/

    /*@ public model_behaviour
      @ requires 0 <= base;
      @ requires 0 <= low <= high;
      @ requires (\bigint) base + high <= Integer.MAX_VALUE;
      @ ensures \result;
      @ static model no_state boolean addJintMonotone(int base, int low, int high) {
      @     return base + low <= base + high;
      @ }
      @*/

    /*@ public model_behaviour
      @ requires 0 <= value && value <= Buffers.MAX_LEN;
      @ requires Buffers.isBlockAligned(value);
      @ ensures \result;
      @ static model no_state boolean blockAlignedDivMod(int value) {
      @     return value / Buffers.BUFFER_SIZE >= 0 &&
      @         value / Buffers.BUFFER_SIZE * Buffers.BUFFER_SIZE == value;
      @ }
      @*/

    /*@ public model_behaviour
      @ requires 0 <= low && low <= high && high <= Buffers.MAX_LEN;
      @ requires Buffers.isBlockAligned(low) && Buffers.isBlockAligned(high);
      @ ensures \result;
      @ static model no_state boolean blockAlignedDivSub(int low, int high) {
      @     return (high - low) / Buffers.BUFFER_SIZE ==
      @         high / Buffers.BUFFER_SIZE - low / Buffers.BUFFER_SIZE;
      @ }
      @*/

    /*@ public model_behaviour
      @ requires 0 <= low && low <= high && high <= Buffers.MAX_LEN;
      @ requires Buffers.isBlockAligned(low) && Buffers.isBlockAligned(high);
      @ ensures \result;
      @ static model no_state boolean blockAlignedDivLe(int low, int high) {
      @     return low / Buffers.BUFFER_SIZE <= high / Buffers.BUFFER_SIZE;
      @ }
      @*/

    /*@ public model_behaviour
      @ requires 0 <= value && value <= Integer.MAX_VALUE;
      @ requires Buffers.isBlockAligned(value);
      @ ensures \result;
      @ static model no_state boolean blockAlignedLeMax(int value) {
      @     return value <= Buffers.MAX_LEN;
      @ }
      @*/

    /*@ public model_behaviour
      @ requires 0 <= start && start <= Buffers.MAX_LEN;
      @ requires Buffers.isBlockAligned(start);
      @ ensures \result;
      @ static model no_state boolean offsetBlockIndex(int base, int start, int block) {
      @     return ((base + start) + block * Buffers.BUFFER_SIZE ==
      @             base + (start / Buffers.BUFFER_SIZE + block) * Buffers.BUFFER_SIZE) &&
      @         ((base + start) + (block + 1) * Buffers.BUFFER_SIZE ==
      @             base + ((start / Buffers.BUFFER_SIZE + block) + 1) * Buffers.BUFFER_SIZE);
      @ }
      @*/

    /*@ public model_behaviour
      @ requires 0 <= start <= stop <= Buffers.MAX_LEN;
      @ ensures \result;
      @ static model no_state boolean blockAlignedSubNonneg(int start, int stop) {
      @     return 0 <= Buffers.blockAligned(stop) - Buffers.blockAligned(start);
      @ }
      @*/

    /*@ public model_behaviour
      @ requires 0 <= start <= stop <= Buffers.MAX_LEN;
      @ ensures \result;
      @ static model no_state boolean blockAlignedSubAligned(int start, int stop) {
      @     return Buffers.isBlockAligned(Buffers.blockAligned(stop) - Buffers.blockAligned(start));
      @ }
      @*/

    /*@ public model_behaviour
      @ requires 0 <= begin;
      @ requires 0 <= fullEnd;
      @ requires 0 <= subStart && subStart <= subEnd && subEnd <= fullEnd;
      @ requires Buffers.isBlockAligned(fullEnd);
      @ requires Buffers.isBlockAligned(subStart) && Buffers.isBlockAligned(subEnd);
      @ requires (\bigint) begin + fullEnd <= Integer.MAX_VALUE;
      @ requires classifier.isClassifiedBlocksRange(values, begin, begin + fullEnd);
      @ ensures \result;
      @ model boolean classifiedBlocksRangeSubrange(Classifier classifier, int[] values, int begin, int fullEnd, int subStart, int subEnd) {
      @     return classifier.isClassifiedBlocksRange(values, begin + subStart, begin + subEnd);
      @ }
      @*/

    /*@ public model_behaviour
      @ requires 0 <= i <= j <= this.num_buckets;
      @ ensures \result;
      @ model boolean bucketStartMonotone(int i, int j) {
      @     return this.bucketStart(i) <= this.bucketStart(j);
      @ }
      @*/

    /*@ public model_behaviour
      @ requires \invariant_for(this);
      @ requires 0 <= bucket <= this.num_buckets;
      @ ensures \result;
      @ model boolean bucketStartsInRange(int bucket) {
      @     return 0 <= (int) this.bucket_starts[bucket] &&
      @         (int) this.bucket_starts[bucket] <= (int) this.bucket_starts[this.num_buckets] &&
      @         (int) this.bucket_starts[this.num_buckets] <= Buffers.MAX_LEN;
      @ }
      @*/

    /*@ public model_behaviour
      @ requires \invariant_for(this);
      @ requires 0 <= i <= j <= this.num_buckets;
      @ ensures \result;
      @ model boolean bucketStartsMonotone(int i, int j) {
      @     return (int) this.bucket_starts[i] <= (int) this.bucket_starts[j];
      @ }
      @*/

    /*@ public model_behaviour
      @ requires \invariant_for(this);
      @ requires 0 <= i <= j <= this.num_buckets;
      @ ensures \result;
      @ model boolean bucketStartMonotoneRaw(int i, int j) {
      @     return Buffers.blockAligned((int) this.bucket_starts[i]) <=
      @         Buffers.blockAligned((int) this.bucket_starts[j]);
      @ }
      @*/

    /*@ public model_behaviour
      @ requires \invariant_for(this);
      @ ensures \result;
      @ model boolean firstEmptyPositionBound() {
      @     return 0 <= this.first_empty_position &&
      @         this.first_empty_position <= (int) this.bucket_starts[this.num_buckets];
      @ }
      @*/

    /*@ public model_behaviour
      @ requires \invariant_for(this);
      @ ensures \result;
      @ model boolean bucketStartZero() {
      @     return this.bucketStart(0) == 0;
      @ }
      @*/

    /*@ public model_behaviour
      @ requires \invariant_for(this);
      @ requires 0 <= bucket <= this.num_buckets;
      @ ensures \result;
      @ model boolean bucketStartAligned(int bucket) {
      @     return Buffers.isBlockAligned(this.bucketStart(bucket));
      @ }
      @*/

    /*@ public model_behaviour
      @ requires \invariant_for(this);
      @ requires 0 <= bucket <= this.num_buckets;
      @ ensures \result;
      @ model boolean bucketStartBounds(int bucket) {
      @     return 0 <= this.bucketStart(bucket) && this.bucketStart(bucket) <= Buffers.MAX_LEN;
      @ }
      @*/

    /*@ public model_behaviour
      @ requires 0 <= bucket < this.num_buckets;
      @ requires this.isAtInitialState();
      @ ensures \result;
      @ model boolean initialNextWriteStart(int bucket) {
      @     return this.nextWriteOf(bucket) == this.bucketStart(bucket);
      @ }
      @*/

    /*@ public model_behaviour
      @ requires 0 <= bucket < this.num_buckets;
      @ requires this.isAtInitialState();
      @ ensures \result;
      @ model boolean initialLastReadMaximal(int bucket) {
      @     return BucketPointers.readIsMaximal(this.bucketStart(bucket), this.lastReadOf(bucket), this.bucketStart(bucket + 1), this.first_empty_position);
      @ }
      @*/

    /*@ public model_behaviour
      @ requires \invariant_for(this);
      @ ensures \result;
      @ model boolean firstEmptyPositionAligned() {
      @     return Buffers.isBlockAligned(this.first_empty_position);
      @ }
      @*/

    /*@ public model_behaviour
      @ requires \invariant_for(this);
      @ requires 0 <= bucket < this.num_buckets;
      @ requires this.isAtInitialState();
      @ ensures \result;
      @ model boolean initialLastReadBounds(int bucket) {
      @     return this.nextWriteOf(bucket) < this.lastReadOf(bucket) ==>
      @         this.bucketStart(bucket) < this.first_empty_position &&
      @         this.lastReadOf(bucket) <= this.first_empty_position &&
      @         this.bucketStart(bucket) <= this.lastReadOf(bucket) &&
      @         0 <= this.bucketStart(bucket) &&
      @         0 <= this.lastReadOf(bucket) &&
      @         Buffers.isBlockAligned(this.bucketStart(bucket)) &&
      @         Buffers.isBlockAligned(this.lastReadOf(bucket));
      @ }
      @*/

    /*@ public model_behaviour
      @ requires \invariant_for(this);
      @ requires 0 <= begin <= end <= values.length;
      @ requires end - begin == (int) this.bucket_starts[this.num_buckets];
      @ ensures \result;
      @ model boolean initialReadRangeBound(int[] values, int begin, int end) {
      @     return 0 <= this.first_empty_position &&
      @         (\bigint) begin + (\bigint) this.first_empty_position <= (\bigint) end &&
      @         begin + this.first_empty_position <= end;
      @ }
      @*/

    /*@ public model_behaviour
      @ requires true;
      @ ensures \result;
      @ static model no_state boolean minConditionalEq(int value, int limit) {
      @     return (value <= limit ? value : limit) == (value < limit ? value : limit);
      @ }
      @*/

    /*@ public model_behaviour
      @ requires begin == end;
      @ ensures \result;
      @ model boolean countElementEmpty(int[] values, int begin, int end, int element) {
      @     return Functions.countElement(values, begin, end, element) == 0;
      @ }
      @*/

    /*@ public model_behaviour
      @ requires begin == end;
      @ ensures \result;
      @ model boolean classCountEmpty(Classifier classifier, int[] values, int begin, int end, int cls) {
      @     return classifier.countClassOfSliceEq(values, begin, end, cls) == 0;
      @ }
      @*/

    /*@ public model_behaviour
      @ requires 0 <= begin <= end;
      @ ensures \result;
      @ model boolean classifierCountBounds(Classifier classifier, int[] values, int begin, int end, int bucket) {
      @     return 0 <= classifier.countClassOfSliceEq(values, begin, end, bucket) &&
      @         classifier.countClassOfSliceEq(values, begin, end, bucket) <= end - begin &&
      @         classifier.countClassOfSliceEq(values, begin, end, bucket) <= 2147483647 &&
      @         -2147483648 <= classifier.countClassOfSliceEq(values, begin, end, bucket);
      @ }
      @*/

    /*@ public model_behaviour
      @ requires \invariant_for(this);
      @ requires 0 <= begin <= end <= values.length;
      @ requires end - begin == (int) this.bucket_starts[this.num_buckets];
      @ requires this.isAtInitialState();
      @ requires 0 <= bucket < this.num_buckets;
      @ ensures \result;
      @ model boolean initialReadPrefixBounds(int[] values, int begin, int end, int bucket) {
      @     return begin <= begin + (this.bucketStart(bucket) < this.first_empty_position ? this.bucketStart(bucket) : this.first_empty_position) &&
      @         begin + (this.bucketStart(bucket) < this.first_empty_position ? this.bucketStart(bucket) : this.first_empty_position) <=
      @             begin + (this.bucketStart(bucket + 1) < this.first_empty_position ? this.bucketStart(bucket + 1) : this.first_empty_position) &&
      @         begin + (this.bucketStart(bucket + 1) < this.first_empty_position ? this.bucketStart(bucket + 1) : this.first_empty_position) <= end;
      @ }
      @*/

    /*@ public model_behaviour
      @ requires \invariant_for(this);
      @ requires 0 <= begin <= end <= values.length;
      @ requires end - begin == (int) this.bucket_starts[this.num_buckets];
      @ requires this.isAtInitialState();
      @ requires 0 <= bucket < this.num_buckets;
      @ ensures \result;
      @ model boolean initialReadBucketCountStep(int[] values, int begin, int end, int bucket, int element) {
      @     return this.elementsToReadOfBucketCountElement(values, begin, end, bucket, element) ==
      @         Functions.countElement(values,
      @             begin + (this.bucketStart(bucket) < this.first_empty_position ? this.bucketStart(bucket) : this.first_empty_position),
      @             begin + (this.bucketStart(bucket + 1) < this.first_empty_position ? this.bucketStart(bucket + 1) : this.first_empty_position),
      @             element);
      @ }
      @*/

    /*@ public model_behaviour
      @ requires \invariant_for(this);
      @ requires 0 <= begin <= end <= values.length;
      @ requires end - begin == (int) this.bucket_starts[this.num_buckets];
      @ requires this.isAtInitialState();
      @ requires 0 <= bucket < this.num_buckets;
      @ ensures \result;
      @ model boolean initialReadBucketClassEqStep(Classifier classifier, int[] values, int begin, int end, int bucket, int cls) {
      @     return this.elementsToReadOfBucketCountClassEq(classifier, values, begin, end, bucket, cls) ==
      @         classifier.countClassOfSliceEq(values,
      @             begin + (this.bucketStart(bucket) < this.first_empty_position ? this.bucketStart(bucket) : this.first_empty_position),
      @             begin + (this.bucketStart(bucket + 1) < this.first_empty_position ? this.bucketStart(bucket + 1) : this.first_empty_position),
      @             cls);
      @ }
      @*/

    /*@ public model_behaviour
      @ requires 0 <= bucket < this.num_buckets;
      @ ensures \result;
      @ model boolean disjointBucketsLemma(int bucket) {
      @     return (\forall int b; 0 <= b < this.num_buckets && b != bucket;
      @         (b < bucket ==> this.bucketStart(b + 1) <= this.bucketStart(bucket)) &&
      @         (b > bucket ==> this.bucketStart(bucket + 1) <= this.bucketStart(b))
      @     );
      @ }
      @*/

    /*@ public model_behaviour
      @ requires 0 <= begin <= end;
      @ requires end - begin == (int) this.bucket_starts[num_buckets];
      @ ensures \result;
      @ model boolean overflowBucketCharacteristic(int begin, int end) {
      @     return (\forall int b; 0 <= b < this.num_buckets;
      @         end - begin < this.nextWriteOf(b) && Buffers.BUFFER_SIZE <= this.writtenCountOfBucket(b) ==>
      @             this.bucketStart(b) < end - begin &&
      @             this.nextWriteOf(b) == this.bucketStart(b + 1) &&
      @             this.bucketStart(b + 1) == this.bucketStart(this.num_buckets)
      @     );
      @ }
      @*/

    /*@ public model_behaviour
      @ requires 0 <= begin <= end;
      @ requires 0 <= bucket < this.num_buckets;
      @ requires end - begin == (int) this.bucket_starts[num_buckets];
      @ requires end - begin < this.nextWriteOf(bucket) && Buffers.BUFFER_SIZE <= this.writtenCountOfBucket(bucket);
      @ requires this.disjointBucketsLemma(bucket);
      @ requires this.overflowBucketCharacteristic(begin, end);
      @ ensures \result;
      @ model boolean overflowBucketUniqueLemma(int begin, int end, int bucket) {
      @     return (\forall int b; 0 <= b < this.num_buckets && b != bucket;
      @         // Show that nextWriteOf(bucket) == bucketStart(bucket) == bucketStart(num_buckets)
      @         // b > bucket: writtenCountOfBucket can't be > 0 since nextWriteOf(b) <= bucketStart(num_buckets)
      @         // b < bucket: bucketStart(bucket) <= end - begin
      @         !(end - begin < this.nextWriteOf(b) && Buffers.BUFFER_SIZE <= this.writtenCountOfBucket(b))
      @     );
      @ }
      @*/

    /*@ public model_behaviour
      @ requires 0 <= b < this.num_buckets;
      @ requires 0 <= begin && (\bigint) begin + this.bucketStart(this.num_buckets) <= Integer.MAX_VALUE;
      @ ensures \result;
      @ // the offsets of bucket b, shifted by begin, do not overflow
      @ model boolean bucketAreaNoOverflow(int begin, int b) {
      @     return 0 <= this.bucketStart(b) && this.bucketStart(b) <= this.nextWriteOf(b) && this.bucketStart(b) <= this.lastReadOf(b) &&
      @         begin + this.bucketStart(b) == (\bigint) begin + this.bucketStart(b) &&
      @         begin + this.nextWriteOf(b) == (\bigint) begin + this.nextWriteOf(b) &&
      @         begin + this.lastReadOf(b) == (\bigint) begin + this.lastReadOf(b) &&
      @         begin + this.bucketStart(b + 1) == (\bigint) begin + this.bucketStart(b + 1);
      @ }
      @*/

    /*@ public model_behaviour
      @ requires 0 <= bucket < this.num_buckets;
      @ requires begin + this.bucketStart(bucket) <= subBegin <= subEnd <= begin + this.bucketStart(bucket + 1);
      @ requires this.disjointBucketsLemma(bucket);
      @ // No overflow of begin + bucket offsets under Java int semantics (with begin < 0 or a wrapping sum the
      @ // ranges below can wrap around and the lemma fails). Callers (Permute) must establish this bound,
      @ // e.g. from 0 <= begin and begin + bucketStart(num_buckets) <= values.length.
      @ requires 0 <= begin && (\bigint) begin + this.bucketStart(this.num_buckets) <= Integer.MAX_VALUE;
      @ ensures \result;
      @ model boolean disjointBucketsAreaLemma(int[] values, int begin, int end, int bucket, int subBegin, int subEnd) {
      @     return (\forall int b; 0 <= b < this.num_buckets && b != bucket;
      @         \disjoint(\dl_arrayRange(values, begin + this.bucketStart(b), begin + this.nextWriteOf(b) - 1), \dl_arrayRange(values, subBegin, subEnd - 1)) &&
      @         \disjoint(\dl_arrayRange(values, begin + this.nextWriteOf(b), begin + this.lastReadOf(b) - 1), \dl_arrayRange(values, subBegin, subEnd - 1))
      @     );
      @ }
      @*/

    /*@ public model_behaviour
      @ requires start <= read <= stop;
      @ static model no_state boolean readIsMaximal(int start, int read, int stop, int first_empty_position) {
      @     return read == (first_empty_position <= start ? start : (stop <= first_empty_position ? stop : first_empty_position));
      @ }
      @*/

    /*@ public model_behaviour
      @ requires 0 <= bucket < this.num_buckets;
      @
      @ accessible this.buffer[2 * bucket..2 * bucket + 1];
      @ model boolean isAtInitialBucketState(int bucket) {
      @     return this.writtenCountOfBucket(bucket) == 0 &&
      @         BucketPointers.readIsMaximal(this.bucketStart(bucket), this.lastReadOf(bucket), this.bucketStart(bucket + 1), this.first_empty_position);
      @ }
      @*/

    /*@ public model_behaviour
      @ requires true;
      @
      @ model boolean isAtInitialState() {
      @     return (\forall int b; 0 <= b < this.num_buckets;
      @         this.isAtInitialBucketState(b)
      @     );
      @ }
      @*/

    /*@ public model_behaviour
      @ requires 0 <= begin <= end <= values.length;
      @ requires end - begin == (int) this.bucket_starts[num_buckets];
      @ requires this.isAtInitialState();
      @ requires classifier.isClassifiedBlocksRange(values, begin, begin + this.first_empty_position);
      @
      @ ensures \result;
      @
      @ model boolean initialReadAreasBlockClassified(Classifier classifier, int[] values, int begin, int end) {
      @     return (\forall int b; 0 <= b < this.num_buckets; this.elementsToReadOfBucketBlockClassified(classifier, values, begin, end, b));
      @ }
      @*/

    /*@ public model_behaviour
      @ requires 0 <= begin <= end <= values.length;
      @ requires end - begin == (int) this.bucket_starts[num_buckets];
      @ requires this.isAtInitialState();
      @
      @ ensures \result;
      @
      @ model boolean initialReadAreasCountLemma(int[] values, int begin, int end) {
      @     return (\forall int iv; 0 <= iv <= this.num_buckets;
      @         (\forall int element; true;
      @             Functions.countElement(values, begin, begin + (this.bucketStart(iv) < first_empty_position ? this.bucketStart(iv) : first_empty_position), element) ==
      @                 (\sum int b; 0 <= b < iv; this.elementsToReadOfBucketCountElement(values, begin, end, b, element))
      @         )
      @     );
      @ }
      @*/

    /*@ public model_behaviour
      @ requires this.initialReadAreasCountLemma(values, begin, end);
      @
      @ ensures \result;
      @
      @ model boolean initialReadAreasCount(int[] values, int begin, int end) {
      @     return (\forall int element; true;
      @             Functions.countElement(values, begin, begin + first_empty_position, element) ==
      @                 this.elementsToReadCountElement(values, begin, end, element)
      @     );
      @ }
      @*/

    /*@ public model_behaviour
      @ requires 0 <= begin <= end <= values.length;
      @ requires end - begin == (int) this.bucket_starts[num_buckets];
      @ requires this.isAtInitialState();
      @
      @ ensures \result;
      @
      @ model boolean initialReadAreasCountBucketElementsLemma(Classifier classifier, int[] values, int begin, int end) {
      @     return (\forall int iv; 0 <= iv <= this.num_buckets;
      @         (\forall int bucket; 0 <= bucket < this.num_buckets;
      @             classifier.countClassOfSliceEq(values, begin, begin + (this.bucketStart(iv) < first_empty_position ? this.bucketStart(iv) : first_empty_position), bucket) ==
      @                 (\sum int b; 0 <= b < iv; this.elementsToReadOfBucketCountClassEq(classifier, values, begin, end, b, bucket))
      @         )
      @     );
      @ }
      @*/

    /*@ public model_behaviour
      @ requires this.initialReadAreasCountBucketElementsLemma(classifier, values, begin, end);
      @
      @ ensures \result;
      @
      @ model boolean initialReadAreasCountBucketElements(Classifier classifier, int[] values, int begin, int end) {
      @     return (\forall int bucket; 0 <= bucket < this.num_buckets;
      @             classifier.countClassOfSliceEq(values, begin, begin + first_empty_position, bucket) ==
      @                 this.elementsToReadCountClassEq(classifier, values, begin, end, bucket)
      @     );
      @ }
      @*/

    /*@ model_behaviour
      @ requires 0 <= start <= stop <= Buffers.MAX_LEN;
      @ ensures \result;
      @ static model no_state boolean alignedBoundariesKeepEnoughSpace(int start, int stop) {
      @     return stop - start - Buffers.bufferSizeForBucketLen(stop - start) <= Buffers.blockAligned(stop) - Buffers.blockAligned(start);
      @ }
      @*/

    /*@ public model_behaviour
      @ requires 0 <= start;
      @ requires stop <= Buffers.MAX_LEN;
      @ requires start <= lastRead && lastRead <= stop;
      @ requires start <= nextWrite && nextWrite <= stop;
      @ requires start == lastRead || lastRead <= firstEmpty;
      @ requires Buffers.isBlockAligned(lastRead) && Buffers.isBlockAligned(nextWrite);
      @ requires nextWrite == start;
      @ requires lastRead == (firstEmpty <= start ? start : (stop <= firstEmpty ? stop : firstEmpty));
      @ requires remaining <= stop - start;
      @ ensures \result;
      @ static no_state model boolean initialBucketInvariantAt(int start, int stop, int lastRead, int nextWrite, int firstEmpty, int remaining) {
      @     return 0 <= start && stop <= Buffers.MAX_LEN &&
      @         start <= lastRead && lastRead <= stop &&
      @         start <= nextWrite && nextWrite <= stop &&
      @         (start == lastRead || lastRead <= firstEmpty) &&
      @         Buffers.isBlockAligned(lastRead) && Buffers.isBlockAligned(nextWrite) &&
      @         nextWrite == start &&
      @         lastRead == (firstEmpty <= start ? start : (stop <= firstEmpty ? stop : firstEmpty)) &&
      @         remaining <= stop - start;
      @ }
      @*/

    /*@ public normal_behaviour
      @ requires Functions.isSortedSliceTransitive(bucket_starts, 0, num_buckets + 1);
      @ requires num_buckets + 1 <= bucket_starts.length;
      @ requires bucket_starts[num_buckets] <= Buffers.MAX_LEN;
      @ requires bucket_starts[0] == 0;
      @ requires 0 <= num_buckets <= Constants.MAX_BUCKETS && 0 <= 2 * num_buckets <= buffer.length;
      @ requires 0 <= first_empty_position <= bucket_starts[num_buckets];
      @ requires Buffers.isBlockAligned(first_empty_position);
      @ requires \disjoint(bucket_starts[*], buffer[*]);
      @
      @ ensures this.num_buckets == num_buckets && this.buffer == buffer && this.first_empty_position == first_empty_position;
      @ ensures bucket_starts[num_buckets] == (int) this.bucket_starts[num_buckets];
      @ ensures this.isAtInitialState();
      @ ensures (\forall int b; 0 <= b < num_buckets;
      @     // enough space to write everything except the buffer content
      @     bucket_starts[b + 1] - bucket_starts[b] - Buffers.bufferSizeForBucketLen(bucket_starts[b + 1] - bucket_starts[b]) <= this.bucketSize(b)
      @ );
      @ ensures (\forall int b; 0 <= b <= num_buckets; this.bucketStart(b) == Buffers.blockAligned(bucket_starts[b]));
      @
      @ assignable buffer[0..2 * num_buckets - 1];
      @*/
    public BucketPointers(final int[] bucket_starts, final int num_buckets, final int first_empty_position, final int[] buffer) {
        //@ set this.num_buckets = num_buckets;
        //@ set this.first_empty_position = first_empty_position;
        //@ set this.bucket_starts = \dl_seq_def_workaround(0, num_buckets + 1, bucket_starts);

        /*@ assert
          @     (\forall int b; 0 <= b <= num_buckets; this.bucketStart(b) == Buffers.blockAligned(bucket_starts[b])) &&
          @     Functions.isSortedSeqTransitive(this.bucket_starts);
          @*/

        this.buffer = buffer;

        /*@ loop_invariant 0 <= bucket && bucket <= num_buckets;
          @ loop_invariant (\forall int b; 0 <= b < bucket;
          @     BucketPointers.initialBucketInvariantAt(
          @         Buffers.blockAligned(bucket_starts[b]),
          @         Buffers.blockAligned(bucket_starts[b + 1]),
          @         this.buffer[2 * b],
          @         this.buffer[2 * b + 1],
          @         this.first_empty_position,
          @         bucket_starts[b + 1] - bucket_starts[b] - Buffers.bufferSizeForBucketLen(bucket_starts[b + 1] - bucket_starts[b])
          @     )
          @ );
          @ loop_invariant Functions.isSortedSeqTransitive(this.bucket_starts);
          @
          @ decreases num_buckets - bucket;
          @
          @ assignable this.buffer[0..2 * num_buckets - 1];
          @*/
        for (int bucket = 0; bucket < num_buckets; ++bucket) {
            //@ assert 0 <= bucket_starts[bucket] <= bucket_starts[bucket + 1] <= bucket_starts[num_buckets];
            int start = Buffers.align_to_next_block(bucket_starts[bucket]);
            int stop = Buffers.align_to_next_block(bucket_starts[bucket + 1]);
            //@ assert start == this.bucketStart(bucket) && stop == this.bucketStart(bucket + 1) && start <= stop;
            int read = -1;

            /*@ normal_behaviour
              @ ensures start <= read <= stop;
              @ ensures Buffers.isBlockAligned(read);
              @ ensures BucketPointers.readIsMaximal(start, read, stop, this.first_empty_position);
              @
              @ assignable \strictly_nothing;
              @*/
            {
                if (first_empty_position <= start) {
                    read = start;
                } else if (stop <= first_empty_position) {
                    read = stop;
                } else {
                    read = first_empty_position;
                }
            }

            this.buffer[2 * bucket] = read;
            this.buffer[2 * bucket + 1] = start;

            //@ assert BucketPointers.alignedBoundariesKeepEnoughSpace(bucket_starts[bucket], bucket_starts[bucket + 1]);
        }
    }

    /*@ public normal_behaviour
      @ requires 0 <= bucket < this.num_buckets;
      @
      @ ensures \result == this.nextWriteOf(bucket);
      @ ensures \result == this.writtenCountOfBucket(bucket) + this.bucketStart(bucket);
      @
      @ assignable \strictly_nothing;
      @*/
    public int write(int bucket) {
        //@ assert this.isValidBucketPointer(bucket);
        final int write_pos = 2 * bucket + 1;
        return this.buffer[write_pos];
    }

    /*@ public normal_behaviour
      @ requires 0 <= bucket < this.num_buckets;
      @ // stated without overflow: under Java int semantics, writtenCount + BUFFER_SIZE wraps for writtenCount == MAX_LEN
      @ requires this.bucketSize(bucket) - this.writtenCountOfBucket(bucket) >= Buffers.BUFFER_SIZE;
      @
      @ ensures \old(this.nextWriteOf(bucket)) + Buffers.BUFFER_SIZE == this.nextWriteOf(bucket);
      @ ensures \old(this.remainingWriteCountOfBucket(bucket)) == this.remainingWriteCountOfBucket(bucket) + Buffers.BUFFER_SIZE;
      @ ensures \old(this.writtenCountOfBucket(bucket)) + Buffers.BUFFER_SIZE == this.writtenCountOfBucket(bucket);
      @ ensures this.lastReadOf(bucket) == \old(this.lastReadOf(bucket));
      @ // read count either decreased or stayed 0
      @ ensures \old(this.toReadCountOfBucket(bucket)) >= Buffers.BUFFER_SIZE ?
      @     this.toReadCountOfBucket(bucket) < \old(this.toReadCountOfBucket(bucket)) :
      @     this.toReadCountOfBucket(bucket) == 0;
      @
      @ ensures \result.position == \old(this.nextWriteOf(bucket));
      @ ensures \result.occupied <==> \old(this.toReadCountOfBucket(bucket)) >= Buffers.BUFFER_SIZE;
      @
      @ assignable this.buffer[2 * bucket + 1];
      @*/
    public Increment increment_write(int bucket) {
        //@ assert this.isValidBucketPointer(bucket);
        //@ assert (\bigint) this.buffer[2 * bucket + 1] + Buffers.BUFFER_SIZE <= this.bucketStart(bucket + 1);
        //@ assert this.nextWriteOf(bucket) == this.buffer[2 * bucket + 1];
        //@ assert this.lastReadOf(bucket) == this.buffer[2 * bucket];
        //@ assert this.writtenCountOfBucket(bucket) == this.buffer[2 * bucket + 1] - this.bucketStart(bucket);
        //@ assert this.remainingWriteCountOfBucket(bucket) == this.bucketStart(bucket + 1) - this.buffer[2 * bucket + 1];
        //@ assert this.toReadCountOfBucket(bucket) == (this.buffer[2 * bucket + 1] < this.buffer[2 * bucket] ? this.buffer[2 * bucket] - this.buffer[2 * bucket + 1] : 0);
        final int read_pos = 2 * bucket;
        final int write_pos = 2 * bucket + 1;
        final int write = this.buffer[write_pos];
        this.buffer[write_pos] += Buffers.BUFFER_SIZE;
        //@ assert this.isValidBucketPointer(bucket);
        //@ assert this.nextWriteOf(bucket) == this.buffer[2 * bucket + 1];
        //@ assert this.lastReadOf(bucket) == this.buffer[2 * bucket];
        //@ assert this.writtenCountOfBucket(bucket) == this.buffer[2 * bucket + 1] - this.bucketStart(bucket);
        //@ assert this.remainingWriteCountOfBucket(bucket) == this.bucketStart(bucket + 1) - this.buffer[2 * bucket + 1];
        //@ assert this.toReadCountOfBucket(bucket) == (this.buffer[2 * bucket + 1] < this.buffer[2 * bucket] ? this.buffer[2 * bucket] - this.buffer[2 * bucket + 1] : 0);
        //@ assert (\forall int b; 0 <= b < this.num_buckets; this.isValidBucketPointer(b));
        //@ assert \invariant_for(this);
        return new Increment(this.buffer[read_pos] > write, write);
    }

    /*@ public normal_behaviour
      @ requires 0 <= bucket < this.num_buckets;
      @
      @ ensures \result <==> this.toReadCountOfBucket(bucket) >= Buffers.BUFFER_SIZE;
      @
      @ assignable \strictly_nothing;
      @*/
    public boolean hasRemainingRead(int bucket) {
        //@ assert this.isValidBucketPointer(bucket);
        //@ assert this.nextWriteOf(bucket) == this.buffer[2 * bucket + 1];
        //@ assert this.lastReadOf(bucket) == this.buffer[2 * bucket];
        //@ assert this.toReadCountOfBucket(bucket) == (this.nextWriteOf(bucket) < this.lastReadOf(bucket) ? this.lastReadOf(bucket) - this.nextWriteOf(bucket) : 0);
        final int read_pos = 2 * bucket;
        final int write_pos = 2 * bucket + 1;
        int read = this.buffer[read_pos];
        final int write = this.buffer[write_pos];
        return read > write;
    }

    /*@ public normal_behaviour
      @ requires 0 <= bucket < this.num_buckets;
      @ requires this.toReadCountOfBucket(bucket) != 0;
      @
      @ ensures \result == this.lastReadOf(bucket);
      @
      @ ensures this.toReadCountOfBucket(bucket) + Buffers.BUFFER_SIZE == \old(this.toReadCountOfBucket(bucket));
      @ ensures \old(this.lastReadOf(bucket)) == this.lastReadOf(bucket) + Buffers.BUFFER_SIZE;
      @ // ensures (\forall int b; 0 <= b < this.num_buckets && b != bucket; this.toReadCountOfBucket(b) == \old(this.toReadCountOfBucket(b)));
      @ // ensures (\forall int b; 0 <= b < this.num_buckets; this.writtenCountOfBucket(b) == \old(this.writtenCountOfBucket(b)));
      @
      @ assignable this.buffer[2 * bucket];
      @*/
    public int decrement_read(int bucket) {
        //@ assert this.isValidBucketPointer(bucket);
        //@ assert this.nextWriteOf(bucket) == this.buffer[2 * bucket + 1];
        //@ assert this.lastReadOf(bucket) == this.buffer[2 * bucket];
        //@ assert this.toReadCountOfBucket(bucket) == (this.nextWriteOf(bucket) < this.lastReadOf(bucket) ? this.lastReadOf(bucket) - this.nextWriteOf(bucket) : 0);
        //@ assert (\bigint) this.buffer[2 * bucket + 1] + Buffers.BUFFER_SIZE <= this.buffer[2 * bucket];
        //@ assert this.buffer[2 * bucket] <= this.first_empty_position;
        final int read_pos = 2 * bucket;
        int read = this.buffer[read_pos];
        read -= Buffers.BUFFER_SIZE;
        this.buffer[read_pos] = read;
        //@ assert this.isValidBucketPointer(bucket);
        //@ assert this.nextWriteOf(bucket) == this.buffer[2 * bucket + 1];
        //@ assert this.lastReadOf(bucket) == this.buffer[2 * bucket];
        //@ assert this.toReadCountOfBucket(bucket) == (this.nextWriteOf(bucket) < this.lastReadOf(bucket) ? this.lastReadOf(bucket) - this.nextWriteOf(bucket) : 0);
        //@ assert (\forall int b; 0 <= b < this.num_buckets; this.isValidBucketPointer(b));
        return read;
    }
}
