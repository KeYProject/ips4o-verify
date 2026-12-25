package de.wiesler;

/*@ spec_java_math @*/
public final class Tree {
    private /*@ spec_public @*/ final int[] tree;
    private /*@ spec_public @*/ final int log_buckets;
    //@ ghost final int num_buckets;
    //@ ghost final int[] sorted_splitters;

    /*@ public invariant 1 <= this.log_buckets <= Constants.LOG_MAX_BUCKETS;
      @ public invariant this.num_buckets == (1 << this.log_buckets);
      @ public invariant 2 <= this.num_buckets <= this.tree.length;
      @ public invariant this.num_buckets <= this.sorted_splitters.length;
      @ public invariant Functions.isSortedSliceTransitive(this.sorted_splitters, 0, this.num_buckets - 1);
      @
      @ invariant (\forall int i; 1 <= i < this.num_buckets; 1 <= Tree.pi(i, this.log_buckets) < this.num_buckets);
      @ invariant (\forall int i; 1 <= i < this.num_buckets; this.tree[i] == this.sorted_splitters[Tree.pi(i, this.log_buckets) - 1]);
      @
      @ accessible \inv: this.tree[*], this.sorted_splitters[*];
      @*/

    /*@ public normal_behaviour
      @ requires 1 <= log_buckets <= Constants.LOG_MAX_BUCKETS;
      @ requires 0 <= (1 << log_buckets) <= sorted_splitters.length;
      @ requires Functions.isSortedSliceTransitive(sorted_splitters, 0, (1 << log_buckets) - 1);
      @ requires (1 << log_buckets) <= tree.length;
      @ requires \disjoint(sorted_splitters[*], tree[*]);
      @
      @ ensures this.log_buckets == log_buckets;
      @ ensures this.tree == tree;
      @ ensures this.sorted_splitters == sorted_splitters;
      @
      @ assignable tree[*];
      @*/
    public Tree(int[] sorted_splitters, int[] tree, int log_buckets) {
        //@ set num_buckets = 1 << log_buckets;
        //@ set this.sorted_splitters = sorted_splitters;
        final int num_buckets = 1 << log_buckets;
        final int num_splitters = num_buckets - 1;
        //@ ghost boolean g0 = Tree.shiftEq(log_buckets, num_buckets);
        //@ ghost boolean g1 = Tree.powMono(1, log_buckets);

        //@ assert 2 <= num_buckets <= tree.length;

        this.log_buckets = log_buckets;
        this.tree = tree;
        this.build(sorted_splitters);
        //@ assert (1 << this.log_buckets) == \dl_pow(2, this.log_buckets);
        //@ assert (\forall int i; 1 <= i < this.num_buckets; Tree.piInRangeLower(i, log_buckets) && Tree.piInRangeUpper(i, log_buckets));
    }

    /*@ public normal_behaviour
      @ requires this.tree != null && sorted_splitters != null;
      @ requires \disjoint(sorted_splitters[*], this.tree[*]);
      @ requires this.num_buckets <= sorted_splitters.length;
      @ requires 1 <= this.log_buckets <= Constants.LOG_MAX_BUCKETS;
      @ requires 2 <= this.num_buckets <= tree.length;
      @ requires this.num_buckets == (1 << this.log_buckets);
      @
      @ ensures (\forall int i; 1 <= i < this.num_buckets; this.tree[i] == sorted_splitters[Tree.pi(i, this.log_buckets) - 1]);
      @
      @ assignable this.tree[*];
      @*/
    /*@ helper */ void build(int[] sorted_splitters) {
        //@ ghost boolean g1 = Tree.powMono(this.log_buckets, 8);
        int num_buckets = 1 << this.log_buckets;
        //@ ghost boolean g0 = Tree.shiftEq(this.log_buckets, num_buckets);
        //@ assert this.num_buckets == num_buckets;

        int tree_offset = 1;
        int offset = num_buckets;
        /*@ loop_invariant 0 <= l <= this.log_buckets;
          @ loop_invariant tree_offset == \dl_pow(2, l);
          @ loop_invariant offset == \dl_pow(2, this.log_buckets - l);
          @ loop_invariant (\forall int i; 1 <= i < tree_offset;
          @     this.tree[i] == sorted_splitters[Tree.pi(i, this.log_buckets) - 1]
          @ );
          @
          @ decreases this.log_buckets - l;
          @ assignable this.tree[*];
          @*/
        for (int l = 0; l < this.log_buckets; ++l) {
            //@ ghost int lbk = this.log_buckets;
            //@ ghost boolean g2 = Tree.buildLevel(lbk, l);
            final int step = offset;
            offset /= 2;

            //@ assert step == \dl_pow(2, this.log_buckets - l);
            //@ assert offset == \dl_pow(2, this.log_buckets - l - 1);
            //@ assert step == offset * 2;
            //@ assert 1 <= offset < num_buckets;
            //@ assert \dl_pow(2, l + 1) <= num_buckets;

            //@ ghost int tree_start_offset = tree_offset;

            //@ assert \dl_pow(2, l + 1) - \dl_pow(2, l) == \dl_pow(2, l);
            //@ assert step * \dl_pow(2, l) == \dl_pow(2, this.log_buckets);
            //@ assert offset - 1 + step * \dl_pow(2, l) >= num_buckets;
            //@ assert offset - 1 + step * (\dl_pow(2, l) - 1) < num_buckets;

            /*@ loop_invariant offset - 1 <= o < step + num_buckets;
              @ loop_invariant o == offset - 1 + step * (tree_offset - tree_start_offset);
              @ loop_invariant \dl_pow(2, l) <= tree_offset <= \dl_pow(2, l + 1);
              @ loop_invariant o >= num_buckets ==> tree_offset == \dl_pow(2, l + 1);
              @ loop_invariant (\forall int i; 1 <= i < tree_offset;
              @     this.tree[i] == sorted_splitters[Tree.pi(i, this.log_buckets) - 1]
              @ );
              @
              @ decreases step + num_buckets - o;
              @ assignable this.tree[*];
              @*/
            for (int o = offset - 1; o < num_buckets; o += step) {
                //@ assert 1 <= tree_offset <= 256 && 0 <= o <= 1023;
                //@ assert 0 <= tree_offset - tree_start_offset <= tree_start_offset && 1 <= tree_start_offset <= 128 && 1 <= offset <= 128;
                //@ ghost boolean g3 = Tree.buildInner(lbk, l, tree_offset, tree_offset - tree_start_offset, tree_start_offset, o, offset, num_buckets, 2 * tree_start_offset, 2 * (tree_offset - tree_start_offset) + 1);
                //@ assert \dl_log(2, tree_offset) == l;
                //@ assert Tree.pi(tree_offset, this.log_buckets) - 1 == o;
                this.tree[tree_offset] = sorted_splitters[o];
                tree_offset += 1;
                //@ assert 1 <= tree_offset <= 256 && 0 <= o + step <= 1023;
                //@ assert 0 <= tree_offset - tree_start_offset <= tree_start_offset;
                //@ ghost boolean g4 = Tree.buildInner(lbk, l, tree_offset, tree_offset - tree_start_offset, tree_start_offset, o + step, offset, num_buckets, 2 * tree_start_offset, 2 * (tree_offset - tree_start_offset) + 1);
            }

            //@ assert tree_offset == \dl_pow(2, l + 1);
        }
    }

    /*@ model_behaviour
      @ requires true;
      @ static no_state model int pi(int b, int log_buckets) {
      @     return (2 * (b - \dl_pow(2, \dl_log(2, b))) + 1) * \dl_pow(2, log_buckets - 1 - \dl_log(2, b));
      @ }
      @*/

    /*@ public model_behaviour
      @ requires 0 <= bucket < this.num_buckets;
      @ accessible this.sorted_splitters[*];
      @
      @ model boolean isClassifiedAs(int value, int bucket) {
      @     return ((0 < bucket ==> this.sorted_splitters[bucket - 1] < value) &&
      @             (bucket < this.num_buckets - 1 ==> value <= this.sorted_splitters[bucket]));
      @ }
      @*/

    /*@ model_behaviour
      @ requires 0 <= i && i <= j && j < this.num_buckets - 1;
      @ requires Functions.isSortedSliceTransitive(this.sorted_splitters, 0, this.num_buckets - 1);
      @ ensures this.sorted_splitters[i] <= this.sorted_splitters[j];
      @ ensures \result;
      @ accessible this.sorted_splitters[*];
      @
      @ model boolean sortedSlicePair(int i, int j) {
      @     return true;
      @ }
      @*/

    /*@ model_behaviour
      @ requires 0 <= b0 && b0 <= 255;
      @ requires 0 <= b1 && b1 <= 255;
      @ requires this.binarySearchInvariant(b0, 1, value);
      @ requires this.binarySearchInvariant(b1, 1, value);
      @ requires Functions.isSortedSliceTransitive(this.sorted_splitters, 0, this.num_buckets - 1);
      @ requires b0 < b1 ==> this.sortedSlicePair(b0, b1 - 1);
      @ requires b1 < b0 ==> this.sortedSlicePair(b1, b0 - 1);
      @ ensures b0 == b1;
      @ ensures \result;
      @ accessible this.sorted_splitters[*];
      @
      @ model boolean binarySearchUnique(int b0, int b1, int value) {
      @     return true;
      @ }
      @*/

    /*@ normal_behaviour
      @ requires this.sorted_splitters[0] < this.sorted_splitters[1];
      @ requires this.num_buckets <= r0 < 2 * this.num_buckets;
      @ requires this.num_buckets <= r1 < 2 * this.num_buckets;
      @ requires this.isClassifiedAs(this.sorted_splitters[0], r0 - this.num_buckets);
      @ requires this.isClassifiedAs(this.sorted_splitters[1], r1 - this.num_buckets);
      @ ensures r0 != r1;
      @ assignable \strictly_nothing;
      @*/
    boolean classifyFirstLemma(int r0, int r1) {
        return true;
    }

    /*@ public model_behaviour
      @ requires this.sorted_splitters[0] < this.sorted_splitters[1];
      @ ensures \result;
      @
      @ model boolean classOfFirstSplitters() {
      @     return this.classify(this.sorted_splitters[0]) != this.classify(this.sorted_splitters[1]);
      @ }
      @*/

    /*@ public model_behaviour
      @ requires \dl_inInt(value);
      @ ensures \result;
      @
      @ model boolean classifyBoundsLemma(int value) {
      @     return this.num_buckets <= this.classify(value) && this.classify(value) < 2 * this.num_buckets;
      @ }
      @*/


    /*@ model_behaviour
      @ requires b >= 1;
      @ ensures \result;
      @ // Provable using powLogMore2
      @ static model boolean piLemmaUpperBound(int b) {
      @     return 2 * (b - \dl_pow(2, \dl_log(2, b))) + 1 < \dl_pow(2, \dl_log(2, b) + 1);
      @ }
      @*/

    /*@ model_behaviour
      @ requires 1 <= b < \dl_pow(2, log_buckets);
      @ requires 1 <= log_buckets;
      @ ensures \result;
      @ static model boolean piInRangeLower(int b, int log_buckets) {
      @     return 1 <= Tree.pi(b, log_buckets);
      @ }
      @*/

    /*@ model_behaviour
      @ requires 1 <= b < \dl_pow(2, log_buckets);
      @ requires 1 <= log_buckets;
      @ requires Tree.piLemmaUpperBound(b);
      @ ensures \result;
      @ static model boolean piInRangeUpper(int b, int log_buckets) {
      @     return Tree.pi(b, log_buckets) < \dl_pow(2, log_buckets);
      @ }
      @*/

    /*@ model_behaviour
      @ requires 1 <= b < \dl_pow(2, log_buckets - 1);
      @ requires 1 <= log_buckets <= Constants.LOG_MAX_BUCKETS;
      @ ensures \result;
      @ static model boolean piLemmaLeft(int b, int log_buckets) {
      @     return Tree.pi(b, log_buckets) - Tree.pi(2 * b, log_buckets) == \dl_pow(2, log_buckets - 2 - \dl_log(2, b));
      @ }
      @*/

    /*@ model_behaviour
      @ requires 1 <= b < \dl_pow(2, log_buckets - 1);
      @ requires 1 <= log_buckets <= Constants.LOG_MAX_BUCKETS;
      @ ensures \result;
      @ static model boolean piLemmaRight(int b, int log_buckets) {
      @     return Tree.pi(2 * b + 1, log_buckets) - Tree.pi(b, log_buckets) == \dl_pow(2, log_buckets - 2 - \dl_log(2, b));
      @ }
      @*/

    /*@ model_behaviour
      @ requires 1 <= b < \dl_pow(2, log_buckets - 1);
      @ requires 1 <= log_buckets <= Constants.LOG_MAX_BUCKETS;
      @ ensures \result;
      @ static model boolean piLemma(int b, int log_buckets) {
      @     return Tree.piLemmaLeft(b, log_buckets) && Tree.piLemmaRight(b, log_buckets);
      @ }
      @*/

    /*@ model_behaviour
      @ requires log_buckets >= 1;
      @ ensures \result;
      @ static model boolean piOf1(int log_buckets) {
      @     return Tree.pi(1, log_buckets) == \dl_pow(2, log_buckets) - \dl_pow(2, log_buckets) / 2;
      @ }
      @*/

    /*@ model_behaviour
      @ requires true;
      @ accessible this.sorted_splitters[*];
      @ model boolean binarySearchInvariant(int b, int d, int value) {
      @     return d - 1 <= b <= this.num_buckets - 1 &&
      @         (b - d == -1 || this.sorted_splitters[b - d] < value) &&
      @         (b == this.num_buckets - 1 || value <= this.sorted_splitters[b]);
      @ }
      @*/

    /*@ model_behaviour
      @ requires this.binarySearchInvariant(b, d, value);
      @ requires 0 <= l < this.log_buckets;
      @ requires d == \dl_pow(2, this.log_buckets - l);
      @ requires this.num_buckets == \dl_pow(2, this.log_buckets);
      @ requires 2 <= d <= this.num_buckets && d % 2 == 0;
      @ ensures \result;
      @ accessible this.sorted_splitters[*];
      @
      @ model boolean binarySearchInvariantLemma(int b, int d, int value, int l) {
      @     return this.binarySearchInvariant(this.sorted_splitters[b - d / 2] < value ? b : b - d / 2, d / 2, value);
      @ }
      @*/

    /*@ model_behaviour
      @ requires true;
      @ // final only no_state
      @ accessible \nothing;
      @ model boolean treeSearchInvariant(int b, int l, int b_bin, int d_bin) {
      @     return \dl_pow(2, l) <= b < \dl_pow(2, l + 1) &&
      @         \dl_log(2, b) == l &&
      @         (l < this.log_buckets ==> b_bin - d_bin / 2 == Tree.pi(b, this.log_buckets) - 1) &&
      @         (l == this.log_buckets ==> b_bin == b - \dl_pow(2, this.log_buckets));
      @ }
      @*/

    /*@ normal_behaviour
      @ requires 0 <= l <= 7;
      @ requires \dl_pow(2, l) <= b < \dl_pow(2, l + 1);
      @ requires 0 <= c <= 1;
      @ requires 1 <= b <= 255;
      @ ensures \dl_pow(2, l + 1) <= 2 * b + c < \dl_pow(2, l + 2);
      @ ensures \dl_log(2, 2 * b + c) == l + 1;
      @ ensures \result;
      @ assignable \strictly_nothing;
      @*/
    static boolean levelBounds(int b, int l, int c) {
        return true;
    }

    /*@ normal_behaviour
      @ requires 0 <= l <= 6;
      @ requires l + 2 <= lb <= 8;
      @ ensures \dl_pow(2, lb - l) == 4 * \dl_pow(2, lb - 2 - l);
      @ ensures \result;
      @ assignable \strictly_nothing;
      @*/
    static boolean quarterStep(int lb, int l) {
        return true;
    }

    /*@ normal_behaviour
      @ requires 0 <= l <= 6;
      @ requires l + 2 <= lb <= 8;
      @ requires 1 <= b <= 127;
      @ requires \dl_pow(2, l) <= b < \dl_pow(2, l + 1);
      @ requires 1 <= Tree.pi(b, lb) < 256;
      @ requires 1 <= Tree.pi(2 * b, lb) < 256;
      @ requires 1 <= Tree.pi(2 * b + 1, lb) < 256;
      @ ensures Tree.pi(2 * b, lb) == Tree.pi(b, lb) - \dl_pow(2, lb - 2 - l);
      @ ensures Tree.pi(2 * b + 1, lb) == Tree.pi(b, lb) + \dl_pow(2, lb - 2 - l);
      @ ensures \result;
      @ assignable \strictly_nothing;
      @*/
    static boolean piStep(int b, int l, int lb) {
        //@ assert \dl_pow(2, l + 1) <= \dl_pow(2, lb - 1);
        //@ assert 1 <= b < \dl_pow(2, lb - 1);
        //@ assert Tree.piLemmaLeft(b, lb);
        //@ assert Tree.piLemmaRight(b, lb);
        return true;
    }

    /*@ normal_behaviour
      @ requires 1 <= lb <= 8;
      @ requires 1 <= b <= 255;
      @ requires \dl_pow(2, lb - 1) <= b < \dl_pow(2, lb);
      @ requires 1 <= Tree.pi(b, lb) < 256;
      @ ensures Tree.pi(b, lb) == 2 * (b - \dl_pow(2, lb - 1)) + 1;
      @ ensures \result;
      @ assignable \strictly_nothing;
      @*/
    static boolean piLastLevel(int b, int lb) {
        return true;
    }

    /*@ normal_behaviour
      @ requires 0 <= l <= 8;
      @ ensures \dl_pow(2, l + 1) == 2 * \dl_pow(2, l);
      @ ensures 1 <= \dl_pow(2, l);
      @ ensures \result;
      @ assignable \strictly_nothing;
      @*/
    static boolean powDouble(int l) {
        return true;
    }

    /*@ normal_behavior
      @ requires 0 <= x <= y <= 8;
      @ ensures \dl_pow(2, x) <= \dl_pow(2, y);
      @ ensures \dl_pow(2, y) <= 256;
      @ ensures \result;
      @ assignable \strictly_nothing;
      @*/
    static boolean powMono(int x, int y) {
        return true;
    }

    /*@ normal_behaviour
      @ requires 0 <= lb <= 8;
      @ requires nb == (1 << lb);
      @ ensures nb == \dl_pow(2, lb);
      @ ensures \result;
      @ assignable \strictly_nothing;
      @*/
    static boolean shiftEq(int lb, int nb) {
        //@ ghost boolean g = Tree.powMono(lb, 8);
        //@ ghost boolean g1 = Tree.powDouble(lb);
        return true;
    }

    /*@ normal_behaviour
      @ requires 0 <= a <= 8 && 0 <= b <= 8 && a + b <= 8;
      @ ensures \dl_pow(2, a + b) == \dl_pow(2, a) * \dl_pow(2, b);
      @ ensures \result;
      @ assignable \strictly_nothing;
      @*/
    static boolean powSum(int a, int b) {
        return true;
    }

    /*@ normal_behaviour
      @ requires 0 <= l < lb <= 8;
      @ ensures \dl_pow(2, l + 1) == 2 * \dl_pow(2, l);
      @ ensures 1 <= \dl_pow(2, l);
      @ ensures \dl_pow(2, lb - l) == 2 * \dl_pow(2, lb - l - 1);
      @ ensures 2 <= \dl_pow(2, lb - l);
      @ ensures \dl_pow(2, lb - l) * \dl_pow(2, l) == \dl_pow(2, lb);
      @ ensures \dl_pow(2, l + 1) <= \dl_pow(2, lb);
      @ ensures \dl_pow(2, lb) <= 256;
      @ ensures \dl_pow(2, l) <= 128 && \dl_pow(2, lb - l - 1) <= 128;
      @ ensures \result;
      @ assignable \strictly_nothing;
      @*/
    static boolean buildLevel(int lb, int l) {
        //@ ghost boolean g = Tree.powSum(lb - l, l);
        //@ ghost boolean g2 = Tree.powMono(l + 1, lb);
        //@ ghost boolean g3 = Tree.powDouble(lb - l - 1);
        //@ ghost boolean g4 = Tree.powDouble(l);
        //@ ghost boolean g5 = Tree.powMono(lb, 8);
        //@ ghost boolean g6 = Tree.powMono(l, 7);
        //@ ghost boolean g7 = Tree.powMono(lb - l - 1, 7);
        return true;
    }

    /*@ normal_behaviour
      @ requires 0 <= k <= 7;
      @ ensures \dl_pow(2, k) == 1 || \dl_pow(2, k) == 2 || \dl_pow(2, k) == 4 || \dl_pow(2, k) == 8
      @      || \dl_pow(2, k) == 16 || \dl_pow(2, k) == 32 || \dl_pow(2, k) == 64 || \dl_pow(2, k) == 128;
      @ ensures \result;
      @ assignable \strictly_nothing;
      @*/
    static boolean powCases(int k) {
        if (k == 0) { return true; }
        if (k == 1) { return true; }
        if (k == 2) { return true; }
        if (k == 3) { return true; }
        if (k == 4) { return true; }
        if (k == 5) { return true; }
        if (k == 6) { return true; }
        return true;
    }

    /*@ normal_behaviour
      @ requires 1 <= ts <= 128 && 0 <= d <= ts && 2 <= nb <= 256 && 0 <= o <= 1024;
      @ requires m == 2 * ts && e == 2 * d + 1;
      @ requires nb == 1 * m;
      @ requires o + 1 == 1 * e;
      @ ensures o < nb ==> d < ts;
      @ ensures o >= nb ==> d == ts;
      @ ensures \result;
      @ assignable \strictly_nothing;
      @*/
    static boolean linCase1(int ts, int d, int o, int nb, int m, int e) {
        return true;
    }

    /*@ normal_behaviour
      @ requires 1 <= ts <= 128 && 0 <= d <= ts && 2 <= nb <= 256 && 0 <= o <= 1024;
      @ requires m == 2 * ts && e == 2 * d + 1;
      @ requires nb == 2 * m;
      @ requires o + 1 == 2 * e;
      @ ensures o < nb ==> d < ts;
      @ ensures o >= nb ==> d == ts;
      @ ensures \result;
      @ assignable \strictly_nothing;
      @*/
    static boolean linCase2(int ts, int d, int o, int nb, int m, int e) {
        return true;
    }

    /*@ normal_behaviour
      @ requires 1 <= ts <= 128 && 0 <= d <= ts && 2 <= nb <= 256 && 0 <= o <= 1024;
      @ requires m == 2 * ts && e == 2 * d + 1;
      @ requires nb == 4 * m;
      @ requires o + 1 == 4 * e;
      @ ensures o < nb ==> d < ts;
      @ ensures o >= nb ==> d == ts;
      @ ensures \result;
      @ assignable \strictly_nothing;
      @*/
    static boolean linCase4(int ts, int d, int o, int nb, int m, int e) {
        return true;
    }

    /*@ normal_behaviour
      @ requires 1 <= ts <= 128 && 0 <= d <= ts && 2 <= nb <= 256 && 0 <= o <= 1024;
      @ requires m == 2 * ts && e == 2 * d + 1;
      @ requires nb == 8 * m;
      @ requires o + 1 == 8 * e;
      @ ensures o < nb ==> d < ts;
      @ ensures o >= nb ==> d == ts;
      @ ensures \result;
      @ assignable \strictly_nothing;
      @*/
    static boolean linCase8(int ts, int d, int o, int nb, int m, int e) {
        return true;
    }

    /*@ normal_behaviour
      @ requires 1 <= ts <= 128 && 0 <= d <= ts && 2 <= nb <= 256 && 0 <= o <= 1024;
      @ requires m == 2 * ts && e == 2 * d + 1;
      @ requires nb == 16 * m;
      @ requires o + 1 == 16 * e;
      @ ensures o < nb ==> d < ts;
      @ ensures o >= nb ==> d == ts;
      @ ensures \result;
      @ assignable \strictly_nothing;
      @*/
    static boolean linCase16(int ts, int d, int o, int nb, int m, int e) {
        return true;
    }

    /*@ normal_behaviour
      @ requires 1 <= ts <= 128 && 0 <= d <= ts && 2 <= nb <= 256 && 0 <= o <= 1024;
      @ requires m == 2 * ts && e == 2 * d + 1;
      @ requires nb == 32 * m;
      @ requires o + 1 == 32 * e;
      @ ensures o < nb ==> d < ts;
      @ ensures o >= nb ==> d == ts;
      @ ensures \result;
      @ assignable \strictly_nothing;
      @*/
    static boolean linCase32(int ts, int d, int o, int nb, int m, int e) {
        return true;
    }

    /*@ normal_behaviour
      @ requires 1 <= ts <= 128 && 0 <= d <= ts && 2 <= nb <= 256 && 0 <= o <= 1024;
      @ requires m == 2 * ts && e == 2 * d + 1;
      @ requires nb == 64 * m;
      @ requires o + 1 == 64 * e;
      @ ensures o < nb ==> d < ts;
      @ ensures o >= nb ==> d == ts;
      @ ensures \result;
      @ assignable \strictly_nothing;
      @*/
    static boolean linCase64(int ts, int d, int o, int nb, int m, int e) {
        return true;
    }

    /*@ normal_behaviour
      @ requires 1 <= ts <= 128 && 0 <= d <= ts && 2 <= nb <= 256 && 0 <= o <= 1024;
      @ requires m == 2 * ts && e == 2 * d + 1;
      @ requires nb == 128 * m;
      @ requires o + 1 == 128 * e;
      @ ensures o < nb ==> d < ts;
      @ ensures o >= nb ==> d == ts;
      @ ensures \result;
      @ assignable \strictly_nothing;
      @*/
    static boolean linCase128(int ts, int d, int o, int nb, int m, int e) {
        return true;
    }

    /*@ normal_behaviour
      @ requires c == 1 || c == 2 || c == 4 || c == 8 || c == 16 || c == 32 || c == 64 || c == 128;
      @ requires 1 <= ts <= 128 && 0 <= d <= ts && 2 <= nb <= 256 && 0 <= o <= 1024;
      @ requires m == 2 * ts && e == 2 * d + 1;
      @ requires nb == c * m;
      @ requires o + 1 == c * e;
      @ ensures o < nb ==> d < ts;
      @ ensures o >= nb ==> d == ts;
      @ ensures \result;
      @ assignable \strictly_nothing;
      @*/
    static boolean linDispatch(int c, int ts, int d, int o, int nb, int m, int e) {
        if(c == 1) {
            Tree.linCase1(ts, d, o, nb, m, e);
            return true;
        }
        if(c == 2) {
            Tree.linCase2(ts, d, o, nb, m, e);
            return true;
        }
        if(c == 4) {
            Tree.linCase4(ts, d, o, nb, m, e);
            return true;
        }
        if(c == 8) {
            Tree.linCase8(ts, d, o, nb, m, e);
            return true;
        }
        if(c == 16) {
            Tree.linCase16(ts, d, o, nb, m, e);
            return true;
        }
        if(c == 32) {
            Tree.linCase32(ts, d, o, nb, m, e);
            return true;
        }
        if(c == 64) {
            Tree.linCase64(ts, d, o, nb, m, e);
            return true;
        }
        if(c == 128) {
            Tree.linCase128(ts, d, o, nb, m, e);
            return true;
        }
        return true;
    }

    /*@ normal_behaviour
      @ requires 0 <= l < lb <= 8;
      @ requires ts == \dl_pow(2, l) && offset == \dl_pow(2, lb - l - 1);
      @ requires 1 <= offset <= 128 && 1 <= ts <= 128 && 2 <= nb <= 256 && 0 <= o <= 1024;
      @ requires 0 <= d <= ts && 1 <= t <= 256 && t == ts + d && m == 2 * ts && e == 2 * d + 1;
      @ requires nb == offset * m;
      @ requires o + 1 == offset * e;
      @ ensures o < nb ==> (d < ts && \dl_log(2, t) == l && Tree.pi(t, lb) - 1 == o);
      @ ensures o >= nb ==> d == ts;
      @ ensures \result;
      @ assignable \strictly_nothing;
      @*/
    static boolean buildInner(int lb, int l, int t, int d, int ts, int o, int offset, int nb, int m, int e) {
        //@ ghost boolean g0 = Tree.buildLevel(lb, l);
        //@ ghost boolean g00 = Tree.powCases(lb - l - 1);
        //@ ghost boolean g01 = Tree.linDispatch(offset, ts, d, o, nb, m, e);
        //@ ghost boolean g2 = d < ts ? Tree.buildIdx(lb, l, t) : true;
        return true;
    }

    /*@ normal_behaviour
      @ requires 0 <= l < lb <= 8;
      @ requires \dl_pow(2, l) <= t < \dl_pow(2, l + 1);
      @ ensures \dl_log(2, t) == l;
      @ ensures Tree.pi(t, lb) == (2 * (t - \dl_pow(2, l)) + 1) * \dl_pow(2, lb - 1 - l);
      @ ensures \result;
      @ assignable \strictly_nothing;
      @*/
    static boolean buildIdx(int lb, int l, int t) {
        return true;
    }

    /*@ normal_behaviour
      @ requires 0 <= lb <= 8;
      @ ensures (1 << lb) == \dl_pow(2, lb);
      @ ensures \result;
      @ assignable \strictly_nothing;
      @*/
    static boolean shiftPow(int lb) {
        return true;
    }

    /*@ normal_behavior
      @ requires 1 <= lb <= 8;
      @ requires 0 <= l < lb;
      @ requires \dl_pow(2, l) <= b < \dl_pow(2, l + 1);
      @ requires d == \dl_pow(2, lb - l);
      @ requires b_bin - d / 2 == Tree.pi(b, lb) - 1;
      @ requires 0 <= c <= 1;
      @ requires 1 <= b <= 255;
      @ requires 0 <= b_bin <= 255;
      @ requires 2 <= d <= 256;
      @ requires 1 <= Tree.pi(b, lb) < 256;
      @ requires l + 1 < lb ==> (1 <= Tree.pi(2 * b, lb) < 256 && 1 <= Tree.pi(2 * b + 1, lb) < 256);
      @ ensures l + 1 < lb ==> (c == 1 ? b_bin : b_bin - d / 2) - d / 2 / 2 == Tree.pi(2 * b + c, lb) - 1;
      @ ensures l + 1 == lb ==> (c == 1 ? b_bin : b_bin - d / 2) == 2 * b + c - \dl_pow(2, lb);
      @ ensures \result;
      @ assignable \strictly_nothing;
      @*/
    static boolean stepCore(int lb, int l, int b, int b_bin, int d, int c) {
        Tree.powDouble(l);
        Tree.powDouble(l + 1);
        Tree.powMono(l + 1, lb);
        if (l < lb - 1) {
            Tree.quarterStep(lb, l);
            Tree.powDouble(lb - 2 - l);
            Tree.powMono(l + 2, lb);
            Tree.powMono(l + 1, lb - 1);
            Tree.powDouble(lb - 1);
            Tree.powMono(lb, lb);
            //@ assert 1 <= b <= 127;
            Tree.piStep(b, l, lb);
        } else {
            Tree.piLastLevel(b, lb);
        }
        return true;
    }

    /*@ model_behaviour
      @ requires 1 <= i < this.num_buckets;
      @ ensures \result;
      @ accessible this.tree[*], this.sorted_splitters[*];
      @
      @ model boolean treeSplitterLemma(int i) {
      @     return this.tree[i] == this.sorted_splitters[Tree.pi(i, this.log_buckets) - 1] &&
      @         1 <= Tree.pi(i, this.log_buckets) < this.num_buckets;
      @ }
      @*/

    /*@ normal_behaviour
      @ requires this.binarySearchInvariant(b_bin, d_bin, value);
      @ requires treeSearchInvariant(b, l, b_bin, d_bin);
      @ requires 0 <= l < this.log_buckets;
      @ requires d_bin == \dl_pow(2, this.log_buckets - l);
      @ requires this.num_buckets == \dl_pow(2, this.log_buckets);
      @ requires 1 <= this.log_buckets <= Constants.LOG_MAX_BUCKETS;
      @ requires 1 <= b <= 255;
      @ requires 0 <= b_bin <= 255;
      @ requires 2 <= d_bin <= 256;
      @ requires this.tree[b] == this.sorted_splitters[b_bin - d_bin / 2];
      @ requires 1 <= Tree.pi(b, this.log_buckets) < 256;
      @ requires l + 1 < this.log_buckets ==> (1 <= Tree.pi(2 * b, this.log_buckets) < 256 && 1 <= Tree.pi(2 * b + 1, this.log_buckets) < 256);
      @ ensures treeSearchInvariant(2 * b + (this.tree[b] < value ? 1 : 0), l + 1, this.sorted_splitters[b_bin - d_bin / 2] < value ? b_bin : b_bin - d_bin / 2, d_bin / 2);
      @ ensures \result;
      @ assignable \strictly_nothing;
      @ accessible this.tree[*], this.sorted_splitters[*];
      @*/
    boolean treeSearchInvariantLemmaImpl(int b, int l, int b_bin, int d_bin, int value) {
        final int lb = this.log_buckets;
        //@ assert 0 <= l <= 7 && l + 1 <= lb;
        Tree.powMono(l + 1, lb);
        final int c = this.tree[b] < value ? 1 : 0;
        Tree.levelBounds(b, l, c);
        Tree.stepCore(lb, l, b, b_bin, d_bin, c);
        return true;
    }

    /*@ normal_behaviour
      @ requires this.binarySearchInvariant(b, d, value);
      @ requires 1 <= d;
      @ requires this.num_buckets <= 256;
      @ ensures 0 <= b <= 255;
      @ ensures \result;
      @ assignable \strictly_nothing;
      @ accessible \nothing;
      @*/
    boolean bsiRange(int b, int d, int value) {
        return true;
    }

    /*@ normal_behaviour
      @ requires this.treeSearchInvariant(b, l, b_bin, d);
      @ requires 0 <= l < this.log_buckets;
      @ requires d == \dl_pow(2, this.log_buckets - l);
      @ requires 0 <= b_bin <= 255;
      @ ensures 1 <= b <= 255 && 2 <= d <= this.num_buckets && d <= 256 && d % 2 == 0;
      @ ensures this.num_buckets == \dl_pow(2, this.log_buckets);
      @ ensures this.tree[b] == this.sorted_splitters[b_bin - d / 2];
      @ ensures 1 <= Tree.pi(b, this.log_buckets) < 256;
      @ ensures l + 1 < this.log_buckets ==> (1 <= Tree.pi(2 * b, this.log_buckets) < 256 && 1 <= Tree.pi(2 * b + 1, this.log_buckets) < 256);
      @ ensures \result;
      @ assignable \strictly_nothing;
      @ accessible this.tree[*], this.sorted_splitters[*];
      @*/
    boolean classifyStepPre(int b, int l, int b_bin, int d, int value) {
        final int lb = this.log_buckets;
        //@ assert 0 <= l <= 7 && l + 1 <= lb;
        Tree.shiftPow(lb);
        Tree.powDouble(l);
        Tree.powDouble(l + 1);
        Tree.powDouble(lb - l - 1);
        Tree.powMono(l + 1, lb);
        Tree.powMono(lb - l, lb);
        Tree.powMono(lb, lb);
        //@ assert this.num_buckets == \dl_pow(2, lb);
        //@ assert 1 <= b <= 255 && 2 <= d <= 256;
        //@ assert 1 <= b < this.num_buckets;
        //@ assert this.treeSplitterLemma(b);
        if (l + 1 < lb) {
            Tree.powMono(l + 2, lb);
            Tree.levelBounds(b, l, 0);
            Tree.levelBounds(b, l, 1);
            //@ assert 2 <= 2 * b && 2 * b + 1 < this.num_buckets;
            //@ assert this.treeSplitterLemma(2 * b);
            //@ assert this.treeSplitterLemma(2 * b + 1);
        }
        return true;
    }

    /*@ normal_behaviour
      @ requires this.binarySearchInvariant(b_bin, d, value);
      @ requires this.treeSearchInvariant(b, l, b_bin, d);
      @ requires 0 <= l < this.log_buckets;
      @ requires d == \dl_pow(2, this.log_buckets - l);
      @ requires 0 <= b_bin <= 255;
      @ requires c == (this.tree[b] < value ? 1 : 0);
      @ requires nbb == (this.sorted_splitters[b_bin - d / 2] < value ? b_bin : b_bin - d / 2);
      @ ensures this.treeSearchInvariant(2 * b + c, l + 1, nbb, d / 2);
      @ ensures 1 <= b <= 255 && d <= 256;
      @ ensures 2 <= d <= this.num_buckets && d % 2 == 0 && this.num_buckets == \dl_pow(2, this.log_buckets);
      @ ensures \result;
      @ assignable \strictly_nothing;
      @ accessible this.tree[*], this.sorted_splitters[*];
      @*/
    boolean classifyStepT(int b, int l, int b_bin, int d, int value, int c, int nbb) {
        this.classifyStepPre(b, l, b_bin, d, value);
        this.treeSearchInvariantLemmaImpl(b, l, b_bin, d, value);
        return true;
    }

    /*@ normal_behaviour
      @ requires this.treeSearchInvariant(b, l, b_bin, d);
      @ requires 0 <= l < this.log_buckets;
      @ requires d == \dl_pow(2, this.log_buckets - l);
      @ requires 0 <= b_bin <= 255;
      @ ensures 1 <= b < this.num_buckets && 2 <= d <= this.num_buckets && d % 2 == 0;
      @ ensures 0 <= b_bin - d / 2 < this.num_buckets - 1;
      @ ensures \result;
      @ assignable \strictly_nothing;
      @ accessible this.tree[*], this.sorted_splitters[*];
      @*/
    boolean classifyIdx(int b, int l, int b_bin, int d) {
        Tree.powMono(l + 1, this.log_buckets);
        Tree.powMono(this.log_buckets, this.log_buckets);
        Tree.powDouble(l);
        Tree.powDouble(this.log_buckets - l - 1);
        Tree.powMono(this.log_buckets - l, this.log_buckets);
        Tree.shiftPow(this.log_buckets);
        //@ assert this.num_buckets == \dl_pow(2, this.log_buckets);
        //@ assert this.treeSplitterLemma(b);
        return true;
    }

    /*@ normal_behaviour
      @ requires this.binarySearchInvariant(b_bin, d, value);
      @ requires 0 <= l < this.log_buckets;
      @ requires d == \dl_pow(2, this.log_buckets - l);
      @ requires this.num_buckets == \dl_pow(2, this.log_buckets);
      @ requires 2 <= d <= this.num_buckets && d % 2 == 0;
      @ requires nbb == (this.sorted_splitters[b_bin - d / 2] < value ? b_bin : b_bin - d / 2);
      @ ensures this.binarySearchInvariant(nbb, d / 2, value);
      @ ensures \result;
      @ assignable \strictly_nothing;
      @ accessible this.tree[*], this.sorted_splitters[*];
      @*/
    boolean classifyBsi(int b_bin, int d, int value, int l, int nbb) {
        //@ assert this.binarySearchInvariantLemma(b_bin, d, value, l);
        return true;
    }

    /*@ normal_behaviour
      @ requires this.binarySearchInvariant(b_bin, d, value);
      @ requires this.treeSearchInvariant(b, l, b_bin, d);
      @ requires 0 <= l < this.log_buckets;
      @ requires d == \dl_pow(2, this.log_buckets - l);
      @ requires 0 <= b_bin <= 255;
      @ requires c == (this.tree[b] < value ? 1 : 0);
      @ requires nbb == (this.sorted_splitters[b_bin - d / 2] < value ? b_bin : b_bin - d / 2);
      @ ensures this.treeSearchInvariant(2 * b + c, l + 1, nbb, d / 2);
      @ ensures this.binarySearchInvariant(nbb, d / 2, value);
      @ ensures d / 2 == \dl_pow(2, this.log_buckets - (l + 1));
      @ ensures 0 <= nbb <= 255;
      @ ensures \result;
      @ assignable \strictly_nothing;
      @ accessible this.tree[*], this.sorted_splitters[*];
      @*/
    boolean classifyStep(int b, int l, int b_bin, int d, int value, int c, int nbb) {
        this.classifyStepT(b, l, b_bin, d, value, c, nbb);
        Tree.powDouble(this.log_buckets - l - 1);
        this.classifyBsi(b_bin, d, value, l, nbb);
        Tree.powMono(this.log_buckets, this.log_buckets);
        //@ assert \dl_pow(2, this.log_buckets) <= 256 && 1 <= d / 2;
        this.bsiRange(nbb, d / 2, value);
        return true;
    }

    /*@ normal_behaviour
      @ requires \dl_inInt(value);
      @ ensures this.num_buckets == \dl_pow(2, this.log_buckets) && 2 <= this.num_buckets <= 256;
      @ ensures \result;
      @ assignable \strictly_nothing;
      @ accessible \nothing;
      @*/
    boolean classifyInit(int value) {
        Tree.powMono(1, this.log_buckets);
        Tree.powMono(this.log_buckets, Constants.LOG_MAX_BUCKETS);
        Tree.shiftPow(this.log_buckets);
        return true;
    }

    /*@ normal_behaviour
      @ requires this.num_buckets == \dl_pow(2, this.log_buckets) && 2 <= this.num_buckets <= 256;
      @ ensures this.binarySearchInvariant(this.num_buckets - 1, this.num_buckets, value);
      @ ensures \result;
      @ assignable \strictly_nothing;
      @ accessible \nothing;
      @*/
    boolean classifyInitB(int value) {
        return true;
    }

    /*@ normal_behaviour
      @ requires this.num_buckets == \dl_pow(2, this.log_buckets) && 2 <= this.num_buckets <= 256;
      @ ensures this.treeSearchInvariant(1, 0, this.num_buckets - 1, this.num_buckets);
      @ ensures \result;
      @ assignable \strictly_nothing;
      @ accessible \nothing;
      @*/
    boolean classifyInitT(int value) {
        //@ assert Tree.piOf1(this.log_buckets);
        return true;
    }

    /*@ normal_behaviour
      @ requires this.binarySearchInvariant(b_bin, 1, value);
      @ requires this.treeSearchInvariant(b, this.log_buckets, b_bin, 1);
      @ requires this.num_buckets == \dl_pow(2, this.log_buckets);
      @ ensures this.num_buckets <= b < 2 * this.num_buckets;
      @ ensures this.isClassifiedAs(value, b - this.num_buckets);
      @ ensures \result;
      @ assignable \strictly_nothing;
      @ accessible \nothing;
      @*/
    boolean classifyExit(int b, int b_bin, int value) {
        Tree.powDouble(this.log_buckets);
        Tree.powMono(this.log_buckets, Constants.LOG_MAX_BUCKETS);
        return true;
    }

    /*@ normal_behaviour
      @ requires \dl_inInt(value);
      @ ensures this.num_buckets <= \result < 2 * this.num_buckets;
      @ ensures this.isClassifiedAs(value, \result - this.num_buckets);
      @ assignable \strictly_nothing;
      @ accessible this.tree[*], this.sorted_splitters[*];
      @ also normal_behaviour
      @ requires \dl_inInt(value);
      @ ensures \result == this.classify(value);
      @ assignable \strictly_nothing;
      @*/
    int classify(int value) {
        //@ ghost boolean r1 = this.classifyInit(value);
        //@ ghost boolean r2 = this.classifyInitB(value);
        //@ ghost boolean r3 = this.classifyInitT(value);
        //@ ghost int b_bin = this.num_buckets - 1;
        //@ ghost int d_bin = this.num_buckets;
        int b = 1;

        /*@ loop_invariant 0 <= l && l <= this.log_buckets;
          @ loop_invariant d_bin == \dl_pow(2, this.log_buckets - l);
          @ loop_invariant 0 <= b_bin <= 255;
          @
          @ // Ghost binary search
          @ loop_invariant this.binarySearchInvariant(b_bin, d_bin, value);
          @ loop_invariant this.treeSearchInvariant(b, l, b_bin, d_bin);
          @
          @ decreases this.log_buckets - l;
          @ assignable \strictly_nothing;
          @*/
        for (int l = 0; l < this.log_buckets; ++l) {
            //@ ghost boolean r4 = this.classifyIdx(b, l, b_bin, d_bin);
            //@ ghost int c = this.tree[b] < value ? 1 : 0;
            //@ ghost int nb_bin = this.sorted_splitters[b_bin - d_bin / 2] < value ? b_bin : b_bin - d_bin / 2;
            //@ ghost boolean r5 = this.classifyStep(b, l, b_bin, d_bin, value, c, nb_bin);
            //@ set d_bin = d_bin / 2;
            //@ set b_bin = nb_bin;
            b = 2 * b + (this.tree[b] < value ? 1 : 0);
        }
        //@ ghost boolean r6 = this.classifyExit(b, b_bin, value);
        return b;
    }

    /*@ normal_behaviour
      @ requires 0 <= len <= b_bins.length && len <= indices.length;
      @ requires 0 <= begin <= values.length && len <= values.length - begin;
      @ requires this.num_buckets == \dl_pow(2, this.log_buckets) && 2 <= this.num_buckets <= 256;
      @ requires (\forall int j; 0 <= j < len; b_bins[j] == this.num_buckets - 1 && indices[j] == 1);
      @ ensures (\forall int i; 0 <= i < len;
      @     this.binarySearchInvariant(b_bins[i], this.num_buckets, values[begin + i]) &&
      @         this.treeSearchInvariant(indices[i], 0, b_bins[i], this.num_buckets) &&
      @         0 <= b_bins[i] <= 255);
      @ ensures \result;
      @ assignable \strictly_nothing;
      @*/
    boolean classifyInitAll(int[] values, int begin, int len, int[] indices, int[] b_bins) {
        /*@ loop_invariant 0 <= k <= len;
          @ loop_invariant (\forall int i; 0 <= i < k;
          @     this.binarySearchInvariant(b_bins[i], this.num_buckets, values[begin + i]) &&
          @         this.treeSearchInvariant(indices[i], 0, b_bins[i], this.num_buckets) &&
          @         0 <= b_bins[i] <= 255);
          @ decreases len - k;
          @ assignable \strictly_nothing;
          @*/
        for (int k = 0; k < len; ++k) {
            final int v = values[begin + k];
            this.classifyInitB(v);
            this.classifyInitT(v);
        }
        return true;
    }

    /*@ normal_behaviour
      @ requires 0 <= len <= b_bins.length && len <= indices.length;
      @ requires 0 <= begin <= values.length && len <= values.length - begin;
      @ requires this.num_buckets == \dl_pow(2, this.log_buckets);
      @ requires (\forall int i; 0 <= i < len;
      @     this.binarySearchInvariant(b_bins[i], 1, values[begin + i]) &&
      @         this.treeSearchInvariant(indices[i], this.log_buckets, b_bins[i], 1));
      @ ensures (\forall int i; 0 <= i < len; this.num_buckets <= indices[i] < 2 * this.num_buckets);
      @ ensures \result;
      @ assignable \strictly_nothing;
      @*/
    boolean classifyExitAll(int[] values, int begin, int len, int[] indices, int[] b_bins) {
        /*@ loop_invariant 0 <= k <= len;
          @ loop_invariant (\forall int i; 0 <= i < k; this.num_buckets <= indices[i] < 2 * this.num_buckets);
          @ decreases len - k;
          @ assignable \strictly_nothing;
          @*/
        for (int k = 0; k < len; ++k) {
            final int v = values[begin + k];
            this.classifyExit(indices[k], b_bins[k], v);
        }
        return true;
    }

    /*@ normal_behaviour
      @ requires 0 <= begin <= end <= values.length;
      @ requires indices.length == end - begin;
      @ requires \disjoint(values[*], indices[*], this.tree[*], this.sorted_splitters[*]);
      @
      @ ensures (\forall int i; 0 <= i < indices.length; this.num_buckets <= indices[i] < 2 * this.num_buckets);
      @ // Needed to bring this method to logic
      @ ensures_free (\forall int i; 0 <= i < indices.length; indices[i] == this.classify(values[begin + i]));
      @
      @ assignable indices[*];
      @*/
    void classify_all(int[] values, int begin, int end, int[] indices) {
        //@ assert values != indices && values != this.tree && values != this.sorted_splitters && indices != this.tree && indices != this.sorted_splitters;
        //@ assert this.tree != this.sorted_splitters;
        Functions.fill(indices, 0, indices.length, 1);

        //@ assert \invariant_for(this);
        //@ ghost boolean r0 = this.classifyInit(0);
        int[] b_bins = new int[indices.length];
        int d_bin = 1 << this.log_buckets;

        /*@ loop_invariant 0 <= o <= indices.length;
          @
          @ // Ghost binary search
          @ loop_invariant (\forall int j; 0 <= j < o;
          @     b_bins[j] == this.num_buckets - 1
          @ );
          @
          @ decreases indices.length - o;
          @ assignable b_bins[*];
          @*/
        for (int o = 0; o < indices.length; ++o) {
            b_bins[o] = (1 << this.log_buckets) - 1;
        }

        //@ ghost boolean r1 = this.classifyInitAll(values, begin, indices.length, indices, b_bins);

        /*@ loop_invariant 0 <= l && l <= this.log_buckets;
          @ loop_invariant d_bin == \dl_pow(2, this.log_buckets - l);
          @
          @ // Ghost binary search
          @ loop_invariant (\forall int i; 0 <= i < indices.length;
          @     this.binarySearchInvariant(b_bins[i], d_bin, values[begin + i]) &&
          @         this.treeSearchInvariant(indices[i], l, b_bins[i], d_bin) &&
          @         0 <= b_bins[i] <= 255
          @ );
          @
          @ decreases this.log_buckets - l;
          @ assignable b_bins[*], indices[*];
          @*/
        for (int l = 0; l < this.log_buckets; ++l) {
            //@ ghost boolean q0 = Tree.powDouble(this.log_buckets - l - 1);
            //@ assert (d_bin / 2) * 2 == d_bin;
            d_bin = d_bin / 2;

            /*@ loop_invariant 0 <= j && j <= indices.length;
              @ loop_invariant d_bin * 2 == \dl_pow(2, this.log_buckets - l);
              @
              @ loop_invariant (\forall int i; 0 <= i < j;
              @     this.binarySearchInvariant(b_bins[i], d_bin, values[begin + i]) &&
              @         this.treeSearchInvariant(indices[i], l + 1, b_bins[i], d_bin) &&
              @         0 <= b_bins[i] <= 255
              @ );
              @
              @ loop_invariant (\forall int i; j <= i < indices.length;
              @     this.binarySearchInvariant(b_bins[i], 2 * d_bin, values[begin + i]) &&
              @         this.treeSearchInvariant(indices[i], l, b_bins[i], 2 * d_bin) &&
              @         0 <= b_bins[i] <= 255
              @ );
              @
              @ decreases indices.length - j;
              @ assignable b_bins[*], indices[*];
              @*/
            for (int j = 0; j < indices.length; ++j) {
                //@ assert indices != b_bins && values != b_bins;
                //@ assert this.sorted_splitters != b_bins && this.tree != b_bins;

                /*@ normal_behaviour
                  @ ensures this.binarySearchInvariant(b_bins[j], d_bin, values[begin + j]) &&
                  @     this.treeSearchInvariant(indices[j], l + 1, b_bins[j], d_bin) &&
                  @     0 <= b_bins[j] <= 255;
                  @ assignable b_bins[j], indices[j];
                  @*/
                {
                    int value = values[begin + j];
                    int b = indices[j];

                    int b_bin = b_bins[j];

                    //@ ghost boolean r2 = this.classifyIdx(b, l, b_bin, 2 * d_bin);
                    //@ ghost boolean r2b = this.classifyStepPre(b, l, b_bin, 2 * d_bin, value);
                    //@ assert this.tree[b] == this.sorted_splitters[b_bin - d_bin];
                    //@ ghost int c = this.tree[b] < value ? 1 : 0;
                    //@ ghost int nb_bin = this.sorted_splitters[b_bin - (2 * d_bin) / 2] < value ? b_bin : b_bin - (2 * d_bin) / 2;
                    //@ ghost boolean r3 = this.classifyStep(b, l, b_bin, 2 * d_bin, value, c, nb_bin);
                    b_bins[j] = this.tree[b] < value ? b_bin : b_bin - d_bin;
                    indices[j] = 2 * b + (this.tree[b] < value ? 1 : 0);
                }
                {;;}
            }
        }

        //@ assert d_bin == 1;
        //@ ghost boolean r4 = this.classifyExitAll(values, begin, indices.length, indices, b_bins);
    }
}
