package de.wiesler.doubles;

/*@ spec_java_math @*/
public final class Ordering {
    /*@ public model_behaviour
      @ requires true;
      @ accessible \nothing;
      @ static no_state model boolean totalLess(double a, double b) {
      @     return !\fp_nan(a) &&
      @         (\fp_nan(b) ||
      @          a < b ||
      @          (a <= 0.0d && a >= 0.0d &&
      @           b <= 0.0d && b >= 0.0d &&
      @           \fp_negative(a) && !\fp_negative(b)));
      @ }
      @*/

    /*@ public model_behaviour
      @ requires true;
      @ accessible \nothing;
      @ static no_state model boolean totalSame(double a, double b) {
      @     return (\fp_nan(a) && \fp_nan(b)) ||
      @         (!\fp_nan(a) && !\fp_nan(b) && a == b && (\fp_negative(a) == \fp_negative(b)));
      @ }
      @*/

    /*@ public normal_behavior
      @ requires true;
      @ ensures \result == totalLess(a, b);
      @ assignable \strictly_nothing;
      @*/
    public static strictfp boolean less(double a, double b) {
        if (a != a) {
            return false;
        }
        if (b != b) {
            return true;
        }
        if (a < b) {
            return true;
        }
        if (a > b) {
            return false;
        }
        return a == 0.0 && 1.0 / a < 0.0 && !(b == 0.0 && 1.0 / b < 0.0);
    }

    /*@ public normal_behavior
      @ requires true;
      @ ensures \result == totalSame(a, b);
      @ assignable \strictly_nothing;
      @*/
    public static boolean same(double a, double b) {
        return !less(a, b) && !less(b, a);
    }

    /*@ public model_behaviour
      @ requires true;
      @ ensures \result;
      @ accessible \nothing;
      @ static no_state model boolean totalLessIrreflexive(double a) {
      @     return !totalLess(a, a);
      @ }
      @*/

    /*@ public model_behaviour
      @ requires true;
      @ ensures \result;
      @ accessible \nothing;
      @ static no_state model boolean totalLessAsymmetric(double a, double b) {
      @     return totalLess(a, b) ==> !totalLess(b, a);
      @ }
      @*/

    /*@ public model_behaviour
      @ requires true;
      @ ensures \result;
      @ accessible \nothing;
      @ static no_state model boolean totalLessTransitive(double a, double b, double c) {
      @     return totalLess(a, b) && totalLess(b, c) ==> totalLess(a, c);
      @ }
      @*/

    /*@ public model_behaviour
      @ requires true;
      @ ensures \result;
      @ accessible \nothing;
      @ static no_state model boolean totalLessTotal(double a, double b) {
      @     return totalLess(a, b) || totalLess(b, a) || totalSame(a, b);
      @ }
      @*/

    /*@ public model_behaviour
      @ requires true;
      @ ensures \result;
      @ accessible \nothing;
      @ static no_state model boolean totalSameReflexive(double a) {
      @     return totalSame(a, a);
      @ }
      @*/

    /*@ public model_behaviour
      @ requires true;
      @ ensures \result;
      @ accessible \nothing;
      @ static no_state model boolean totalSameSymmetric(double a, double b) {
      @     return totalSame(a, b) ==> totalSame(b, a);
      @ }
      @*/

    /*@ public model_behaviour
      @ requires true;
      @ ensures \result;
      @ accessible \nothing;
      @ static no_state model boolean totalSameTransitive(double a, double b, double c) {
      @     return totalSame(a, b) && totalSame(b, c) ==> totalSame(a, c);
      @ }
      @*/

    /*@ public model_behaviour
      @ requires true;
      @ ensures \result;
      @ accessible \nothing;
      @ static no_state model boolean totalSameCongruentLeft(double a, double b, double c) {
      @     return totalSame(a, b) && totalLess(a, c) ==> totalLess(b, c);
      @ }
      @*/

    /*@ public model_behaviour
      @ requires true;
      @ ensures \result;
      @ accessible \nothing;
      @ static no_state model boolean totalSameCongruentRight(double a, double b, double c) {
      @     return totalSame(a, b) && totalLess(c, a) ==> totalLess(c, b);
      @ }
      @*/
}
