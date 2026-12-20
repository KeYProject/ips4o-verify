package de.wiesler.doubles;

import org.junit.jupiter.api.Test;
import org.junit.jupiter.params.ParameterizedTest;
import org.junit.jupiter.params.provider.ValueSource;

import java.util.HashMap;
import java.util.Map;
import java.util.Random;

import static org.junit.jupiter.api.Assertions.*;

public class DoubleTestCases {

    private static final int SIZE = 10_000;

    @Test
    void testOrdering() {
        assertTrue(Ordering.less(-0.0, 0.0));
        assertFalse(Ordering.less(0.0, -0.0));
        assertTrue(Ordering.same(-0.0, -0.0));
        assertTrue(Ordering.same(0.0, 0.0));
        assertFalse(Ordering.same(-0.0, 0.0));

        double nan1 = Double.NaN;
        double nan2 = 0.0 / 0.0;
        assertFalse(Ordering.less(nan1, nan2));
        assertFalse(Ordering.less(nan2, nan1));
        assertTrue(Ordering.same(nan1, nan2));
        assertTrue(Ordering.less(1.0, nan1));
        assertFalse(Ordering.less(nan1, 1.0));
        assertTrue(Ordering.less(Double.POSITIVE_INFINITY, nan1));
        assertTrue(Ordering.less(Double.NEGATIVE_INFINITY, -1.0));
        assertTrue(Ordering.less(1.0, Double.POSITIVE_INFINITY));
    }

    @ParameterizedTest
    @ValueSource(ints = {0, 1, 2, 3, 4, 5, 6, 7, 8, 9})
    void doRandomTest(int seed) {
        Random r = new Random(seed);
        double[] array = new double[SIZE];
        for (int i = 0; i < array.length; i++) {
            int kind = r.nextInt(20);
            if (kind == 0) {
                array[i] = Double.NaN;
            } else if (kind == 1) {
                array[i] = Double.POSITIVE_INFINITY;
            } else if (kind == 2) {
                array[i] = Double.NEGATIVE_INFINITY;
            } else if (kind == 3) {
                array[i] = (r.nextBoolean() ? 0.0 : -0.0);
            } else if (kind == 4) {
                array[i] = (r.nextInt(5) - 2) * 0.0;
            } else {
                array[i] = (r.nextDouble() - 0.5) * 1000.0;
            }
        }
        doTest(array);
    }

    @Test
    void testEmpty() {
        doTest(new double[0]);
    }

    @Test
    void testSingleton() {
        doTest(new double[]{42.5});
    }

    @Test
    void testAllZeros() {
        doTest(new double[SIZE]);
    }

    @Test
    void testSignedZeros() {
        double[] array = new double[1024];
        for (int i = 0; i < array.length; i++) {
            array[i] = (i % 2 == 0) ? -0.0 : 0.0;
        }
        double[] original = array.clone();
        doTest(array);
        assertTrue(Ordering.less(array[0], array[array.length - 1]));
        assertEquals(count(original), count(array));
    }

    @Test
    void testNaNs() {
        double[] array = new double[256];
        java.util.Arrays.fill(array, Double.NaN);
        array[17] = -3.0;
        array[200] = Double.POSITIVE_INFINITY;
        doTest(array);
    }

    @Test
    void testInfinities() {
        double[] array = new double[]{
                Double.POSITIVE_INFINITY, -1.0, Double.NaN,
                Double.NEGATIVE_INFINITY, 0.0, -0.0, 1.0
        };
        doTest(array);
    }

    @Test
    void testEmptyAndSingletonRanges() {
        double[] array = new double[]{5.0, 3.0, -0.0, 0.0, Double.NaN, 1.0};
        double[] original = array.clone();
        Sorter.sort(array, 2, 2, new Storage());
        assertArrayEquals(original, array);
        Sorter.sort(array, 2, 3, new Storage());
        assertArrayEquals(original, array);

        Map<Long, Integer> orgCount = count(array);
        Sorter.sort(array, 1, 5, new Storage());
        assertEquals(orgCount, count(array));
        assertEquals(5.0, array[0]);
        assertEquals(1.0, array[5]);
        checkSorted(java.util.Arrays.copyOfRange(array, 1, 5));
        assertTrue(Ordering.less(-0.0, 0.0));
    }

    @Test
    void testAlreadySorted() {
        double[] array = new double[SIZE];
        for (int i = 0; i < array.length; i++) {
            array[i] = i;
        }
        doTest(array);
    }

    @Test
    void testReverse() {
        double[] array = new double[SIZE];
        for (int i = 0; i < array.length; i++) {
            array[i] = SIZE - i;
        }
        doTest(array);
    }

    @Test
    void testDuplicates() {
        double[] array = new double[SIZE];
        for (int i = 0; i < array.length; i++) {
            array[i] = i % 17;
        }
        doTest(array);
    }

    private static void doTest(double[] array) {
        Map<Long, Integer> orgCount = count(array);
        Sorter.sort(array);
        Map<Long, Integer> newCount = count(array);
        checkSorted(array);
        assertEquals(orgCount, newCount, "Multiset preservation under total order");
    }

    private static void checkSorted(double[] array) {
        for (int i = 1; i < array.length; i++) {
            assertTrue(Double.compare(array[i - 1], array[i]) <= 0,
                    "Sortedness at index " + i);
        }
    }

    private static Map<Long, Integer> count(double[] array) {
        Map<Long, Integer> result = new HashMap<>();
        for (double val : array) {
            long key = Double.isNaN(val) ? Double.doubleToLongBits(Double.NaN)
                    : Double.doubleToLongBits(val);
            result.put(key, result.getOrDefault(key, 0) + 1);
        }
        return result;
    }
}
