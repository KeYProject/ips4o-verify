package de.wiesler;

/*@ spec_java_math @*/
public final class PartitionResult {
    public final int num_buckets;
    public final boolean equal_buckets;

    /*@ public normal_behaviour
      @ ensures_free this.num_buckets == num_buckets && this.equal_buckets == equal_buckets;
      @
      @ assignable \nothing;
      @*/
    public PartitionResult(int num_buckets, boolean equal_buckets) {
        this.num_buckets = num_buckets;
        this.equal_buckets = equal_buckets;
    }
}
