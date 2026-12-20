package de.wiesler.doubles;

/*@ spec_java_math @*/
public final class Storage {
    /*@ public normal_behaviour
      @ requires len >= 0;
      @ ensures \result.length == len;
      @ ensures \fresh(\result);
      @ ensures (\forall int i; 0 <= i < len; \result[i] == 0);
      @ assignable \nothing;
      @*/
    static int[] createArray(int len) {
        return new int[len];
    }

    /*@ public normal_behaviour
      @ requires len >= 0;
      @ ensures \result.length == len;
      @ ensures \fresh(\result);
      @ ensures (\forall int i; 0 <= i < len; Ordering.totalSame(\result[i], 0.0d));
      @ assignable \nothing;
      @*/
    static double[] createDoubleArray(int len) {
        return new double[len];
    }

    final double[] tree;
    final double[] splitters;
    final int[] bucket_pointers;
    final double[] buffers_buffer;
    final int[] buffers_indices;
    final double[] swap_1;
    final double[] swap_2;
    final double[] overflow;

    //@ ghost final \locset allArrays;

    /*@ public instance invariant this.tree.length == Classifier.STORAGE_SIZE &&
      @     this.splitters.length == Classifier.STORAGE_SIZE &&
      @     this.bucket_pointers.length == 2 * Constants.MAX_BUCKETS &&
      @     this.buffers_buffer.length == Buffers.BUFFER_SIZE * Constants.MAX_BUCKETS &&
      @     this.buffers_indices.length == Constants.MAX_BUCKETS &&
      @     this.swap_1.length == Buffers.BUFFER_SIZE &&
      @     this.swap_2.length == Buffers.BUFFER_SIZE &&
      @     this.overflow.length == Buffers.BUFFER_SIZE;
      @*/

    /*@ public instance invariant this.allArrays == \set_union(
      @     \set_union(
      @         \set_union(
      @             \all_fields(tree),
      @             \all_fields(splitters)
      @         ),
      @         \set_union(
      @             \all_fields(bucket_pointers),
      @             \all_fields(buffers_buffer)
      @         )
      @     ),
      @     \set_union(
      @         \set_union(
      @             \all_fields(buffers_indices),
      @             \all_fields(swap_1)
      @         ),
      @         \set_union(
      @             \all_fields(swap_2),
      @             \all_fields(overflow)
      @         )
      @     )
      @ );
      @*/

    /*@ public instance invariant \disjoint(
      @     \all_fields(tree),
      @     \all_fields(splitters),
      @     \all_fields(bucket_pointers),
      @     \all_fields(buffers_buffer),
      @     \all_fields(buffers_indices),
      @     \all_fields(swap_1),
      @     \all_fields(swap_2),
      @     \all_fields(overflow)
      @ );
      @*/

    //@ accessible \inv: this.*;

    /*@ public normal_behaviour
      @ ensures \fresh(this.allArrays);
      @ assignable \nothing;
      @*/
    public Storage() {
        this.splitters = createDoubleArray(Classifier.STORAGE_SIZE);
        this.tree = createDoubleArray(Classifier.STORAGE_SIZE);
        this.bucket_pointers = createArray(2 * Constants.MAX_BUCKETS);
        this.buffers_buffer = createDoubleArray(Buffers.BUFFER_SIZE * Constants.MAX_BUCKETS);
        this.buffers_indices = createArray(Constants.MAX_BUCKETS);
        this.swap_1 = createDoubleArray(Buffers.BUFFER_SIZE);
        this.swap_2 = createDoubleArray(Buffers.BUFFER_SIZE);
        this.overflow = createDoubleArray(Buffers.BUFFER_SIZE);

        //@ set this.allArrays = \set_union(\set_union(\set_union(\all_fields(tree), \all_fields(splitters)), \set_union(\all_fields(bucket_pointers), \all_fields(buffers_buffer))), \set_union(\set_union(\all_fields(buffers_indices), \all_fields(swap_1)), \set_union(\all_fields(swap_2), \all_fields(overflow))));
    }
}
