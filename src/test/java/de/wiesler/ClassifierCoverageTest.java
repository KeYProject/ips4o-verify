package de.wiesler;

import org.junit.jupiter.api.Test;

import static org.junit.jupiter.api.Assertions.*;

public class ClassifierCoverageTest {

    @Test
    void nonEqualClassifierClassifiesAndFillsIndices() {
        int[] splitters = new int[Classifier.STORAGE_SIZE];
        int[] tree = new int[Classifier.STORAGE_SIZE];
        int[] prefix = {10, 20, 30, 40, 50};
        System.arraycopy(prefix, 0, splitters, 0, prefix.length);

        Classifier classifier = Classifier.from_sorted_samples(splitters, tree, prefix.length, 8);
        assertFalse(classifier.equal_buckets());
        assertEquals(8, classifier.num_buckets());
        assertArrayEquals(prefix, java.util.Arrays.copyOf(splitters, prefix.length));

        int[] values = {-100, 0, 10, 11, 20, 21, 30, 31, 40, 41, 50, 51, 100};
        for (int value : values) {
            int bucket = classifier.classify(value);
            assertEquals(expectedNonEqualBucket(splitters, 8, value), bucket,
                    "classify(" + value + ")");
        }

        int[] allValues = {-5, 10, 20, 21, 50, 51, 1000};
        int[] indices = new int[allValues.length];
        classifier.classify_all(allValues, 0, allValues.length, indices);
        for (int i = 0; i < allValues.length; i++) {
            assertEquals(classifier.classify(allValues[i]), indices[i]);
        }
    }

    @Test
    void classifyLocallyHandlesLessThanOneBatch() {
        int[] splitters = new int[Classifier.STORAGE_SIZE];
        int[] tree = new int[Classifier.STORAGE_SIZE];
        int[] prefix = {10, 20, 30, 40, 50};
        System.arraycopy(prefix, 0, splitters, 0, prefix.length);
        Classifier classifier = Classifier.from_sorted_samples(splitters, tree, prefix.length, 8);

        int[] values = {-100, 0, 10, 11, 20, 21, 30, 31, 40, 41};
        int numBuckets = classifier.num_buckets();
        int[] bucketStarts = new int[numBuckets + 1];
        Buffers buffers = new Buffers(
                new int[Buffers.BUFFER_SIZE * Constants.MAX_BUCKETS],
                new int[Constants.MAX_BUCKETS],
                numBuckets
        );

        int write = classifier.classify_locally(values, 0, values.length, bucketStarts, buffers);
        assertEquals(0, write);

        int prefixCount = 0;
        for (int bucket = 0; bucket < numBuckets; bucket++) {
            int expectedCount = 0;
            for (int value : values) {
                if (classifier.classify(value) == bucket) {
                    expectedCount++;
                }
            }
            assertEquals(prefixCount, bucketStarts[bucket]);
            assertEquals(expectedCount, bucketStarts[bucket + 1] - bucketStarts[bucket]);
            assertEquals(expectedCount, buffers.len(bucket));
            prefixCount += expectedCount;
        }
        assertEquals(values.length, prefixCount);
        assertEquals(prefixCount, bucketStarts[numBuckets]);
    }

    @Test
    void equalBucketClassifierClassifiesAllBoundaries() {
        int[] splitters = new int[Classifier.STORAGE_SIZE];
        int[] tree = new int[Classifier.STORAGE_SIZE];
        for (int i = 0; i < 8; i++) {
            splitters[i] = (i + 1) * 10;
        }

        Classifier classifier = Classifier.from_sorted_samples(splitters, tree, 8, 16);
        assertTrue(classifier.equal_buckets());
        assertEquals(32, classifier.num_buckets());

        int[] values = {
                -100, 9, 10, 11, 19, 20, 21, 29, 30, 31, 39, 40, 41,
                49, 50, 51, 59, 60, 61, 69, 70, 71, 79, 80, 81, 100
        };
        for (int value : values) {
            int bucket = classifier.classify(value);
            assertTrue(bucket >= 0 && bucket < classifier.num_buckets(), "bucket range for " + value);
            assertTrue(isClassifiedAs(splitters, true, classifier.num_buckets(), value, bucket),
                    "classification of " + value + " as " + bucket);
        }

        int[] allValues = {-100, 10, 20, 50, 80, 81, 0, 100};
        int begin = 1;
        int end = allValues.length;
        int[] indices = new int[end - begin];
        classifier.classify_all(allValues, begin, end, indices);
        for (int i = 0; i < indices.length; i++) {
            assertEquals(classifier.classify(allValues[begin + i]), indices[i]);
        }
    }

    private static int expectedNonEqualBucket(int[] splitters, int numBuckets, int value) {
        int bucket = 0;
        while (bucket < numBuckets - 1 && splitters[bucket] < value) {
            bucket++;
        }
        return bucket;
    }

    private static boolean isClassifiedAs(
            int[] splitters, boolean equalBuckets, int numBuckets, int value, int bucket
    ) {
        if (equalBuckets) {
            if (bucket % 2 == 0 || bucket == numBuckets - 1) {
                return (bucket <= 0 || splitters[bucket / 2 - 1] < value)
                        && (bucket >= numBuckets - 1 || value < splitters[bucket / 2]);
            }
            return splitters[bucket / 2] == value
                    && (bucket / 2 <= 0 || splitters[bucket / 2 - 1] < value);
        }
        return (bucket <= 0 || splitters[bucket - 1] < value)
                && (bucket >= numBuckets - 1 || value <= splitters[bucket]);
    }
}
