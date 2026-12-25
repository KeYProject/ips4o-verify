package de.wiesler;

import org.junit.jupiter.api.Test;

import java.util.Arrays;
import java.util.Random;

import static org.junit.jupiter.api.Assertions.*;

public class SorterCoverageTest {

    @Test
    void sortHandlesBoundaryLengths() {
        int[] empty = {};
        Sorter.sort(empty);
        assertArrayEquals(new int[] {}, empty);

        int[] single = {42};
        Sorter.sort(single);
        assertArrayEquals(new int[] {42}, single);

        Random random = new Random(123);
        for (int length : new int[] {2, 127, 128, 129}) {
            int[] values = new int[length];
            for (int i = 0; i < length; i++) {
                values[i] = random.nextInt();
            }
            assertSorts(values);
        }
    }

    @Test
    void insertionAndFallbackSortRespectSlices() {
        int[] values = {9, 4, 3, 7, 1, 8, 2};
        Sorter.insertion_sort(values, 1, 6);
        assertArrayEquals(new int[] {9, 1, 3, 4, 7, 8, 2}, values);

        int[] unchanged = {5, 4, 3, 2, 1};
        Sorter.insertion_sort(unchanged, 2, 3);
        assertArrayEquals(new int[] {5, 4, 3, 2, 1}, unchanged);

        int[] reversed = {8, 6, 4, 2, 0, 7, 5};
        Sorter.fallback_sort(reversed, 0, 5);
        assertArrayEquals(new int[] {0, 2, 4, 6, 8, 7, 5}, reversed);
    }

    @Test
    void equalBucketsAreUsedWhenManySampledSplittersRepeat() {
        int[] values = new int[4096];
        int[] equalityValues = {0, 10, 20, 30, 40, 50, 60, 70, 80, 90};
        int[] betweenValues = {5, 15, 25, 35, 45, 55, 65, 75, 85};
        int[] belowValues = {-30, -10};
        int[] aboveValues = {95, 105, 115};

        for (int i = 0; i < 255; i++) {
            values[i] = equalityValues[i % equalityValues.length];
        }
        for (int i = 255; i < values.length; i++) {
            switch (i % 5) {
                case 0:
                case 1:
                    values[i] = equalityValues[i % equalityValues.length];
                    break;
                case 2:
                    values[i] = betweenValues[i % betweenValues.length];
                    break;
                case 3:
                    values[i] = aboveValues[i % aboveValues.length];
                    break;
                default:
                    values[i] = belowValues[i % belowValues.length];
                    break;
            }
        }

        assertSorts(values);
    }

    @Test
    void duplicateHeavyArraysAreSorted() {
        int[] values = new int[2000];
        for (int i = 0; i < values.length; i++) {
            values[i] = i % 4;
        }
        assertSorts(values);
    }

    @Test
    void allEqualInputUsesFallbackSort() {
        int[] values = new int[1000];
        Arrays.fill(values, 17);
        assertSorts(values);
    }

    private static void assertSorts(int[] values) {
        int[] expected = values.clone();
        Arrays.sort(expected);
        Sorter.sort(values);
        assertArrayEquals(expected, values);
    }
}
