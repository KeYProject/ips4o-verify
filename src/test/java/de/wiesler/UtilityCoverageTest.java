package de.wiesler;

import org.junit.jupiter.api.Test;

import static org.junit.jupiter.api.Assertions.*;

public class UtilityCoverageTest {

    @Test
    void utilityClassesHaveUsableConstructors() {
        assertNotNull(new Constants());
        assertNotNull(new Functions());
        assertNotNull(new Partition());
        assertNotNull(new Permute());
        assertNotNull(new Cleanup());
        assertNotNull(new Sorter());
    }

    @Test
    void constantsLog2CoversAllBranches() {
        int[] values = {
                1, 2, 3, 4, 7, 8, 15, 16, 31, 32, 255, 256, 257,
                4096, 65535, 65536, 100000, Integer.MAX_VALUE
        };

        for (int value : values) {
            assertEquals(31 - Integer.numberOfLeadingZeros(value), Constants.log2(value),
                    "log2(" + value + ")");
            Constants.testContracts(value);
        }

        Constants.testContracts(-1);
        Constants.testContracts(0);
        assertEquals(1, Constants.toInt(true));
        assertEquals(0, Constants.toInt(false));
        assertTrue(Constants.cmp(1, 2));
        assertFalse(Constants.cmp(2, 2));
        assertFalse(Constants.cmp(3, 2));
    }

    @Test
    void functionsCoverMinMaxAndArrayHelpers() {
        assertEquals(7, Functions.max(7, 3));
        assertEquals(7, Functions.max(3, 7));
        assertEquals(5, Functions.max(5, 5));
        assertEquals(3, Functions.min(3, 7));
        assertEquals(3, Functions.min(7, 3));
        assertEquals(5, Functions.min(5, 5));

        int[] untouched = {4, 3, 2, 1};
        Functions.select_n(untouched, 0, untouched.length, untouched.length);
        assertArrayEquals(new int[] {4, 3, 2, 1}, untouched);

        int[] filled = {9, 9, 9, 9, 9};
        Functions.fill(filled, 1, 4, 7);
        assertArrayEquals(new int[] {9, 7, 7, 7, 9}, filled);
        Functions.fill(filled, 2, 2, 42);
        assertArrayEquals(new int[] {9, 7, 7, 7, 9}, filled);

        int[] src = {10, 11, 12, 13, 14};
        int[] dest = {-1, -1, -1, -1, -1};
        Functions.copy_nonoverlapping(src, 1, dest, 2, 3);
        assertArrayEquals(new int[] {-1, -1, 11, 12, 13}, dest);
        Functions.copy_nonoverlapping(src, 4, dest, 0, 0);
        assertArrayEquals(new int[] {-1, -1, 11, 12, 13}, dest);

        int[] sampleSource = {1, 2, 2, 2, 3, 4};
        int[] target = new int[5];
        int copied = Functions.copy_unique(sampleSource, 0, sampleSource.length, 3, 1, target);
        assertEquals(2, copied);
        assertArrayEquals(new int[] {1, 2, 0, 0, 0}, target);
    }

    @Test
    void buffersCoverContractsAndCoreOperations() {
        int[] offsets = {
                -10, 0, 1, 2, 255, 256, 257, 512, 1024, Buffers.MAX_LEN, Buffers.MAX_LEN + 1
        };
        for (int offset : offsets) {
            Buffers.testContracts(offset);
        }
        for (int offset : new int[] {0, 1, 255, 256, 257, 1024, Buffers.MAX_LEN}) {
            int expected = (offset + Buffers.BUFFER_SIZE - 1) & (-Buffers.BUFFER_SIZE);
            assertEquals(expected, Buffers.align_to_next_block(offset), "align(" + offset + ")");
        }

        int[] buffer = new int[Buffers.BUFFER_SIZE * Constants.MAX_BUCKETS];
        int[] indices = new int[Constants.MAX_BUCKETS];
        indices[3] = 7;
        Buffers buffers = new Buffers(buffer, indices, 3);
        assertEquals(7, indices[3]);
        assertEquals(0, buffers.len(0));
        assertEquals(0, buffers.len(1));

        for (int i = 0; i < Buffers.BUFFER_SIZE; i++) {
            buffers.push(0, 1000 + i);
        }
        assertEquals(Buffers.BUFFER_SIZE, buffers.len(0));
        assertEquals(1000, buffer[0]);
        assertEquals(1000 + Buffers.BUFFER_SIZE - 1, buffer[Buffers.BUFFER_SIZE - 1]);

        int[] values = new int[300];
        buffers.flush(0, values, 7, 7 + Buffers.BUFFER_SIZE);
        assertEquals(0, buffers.len(0));
        for (int i = 0; i < Buffers.BUFFER_SIZE; i++) {
            assertEquals(1000 + i, values[7 + i]);
        }

        buffers.push(0, 7);
        buffers.push(0, 8);
        buffers.push(0, 9);
        assertEquals(3, buffers.len(0));

        int[] distributed = new int[60];
        for (int i = 0; i < distributed.length; i++) {
            distributed[i] = -1;
        }
        buffers.distribute(0, distributed, 10, 2, 50, 1);
        assertEquals(7, distributed[10]);
        assertEquals(8, distributed[11]);
        assertEquals(9, distributed[50]);
        assertEquals(-1, distributed[12]);
        assertEquals(-1, distributed[49]);
    }

    @Test
    void storageAndSmallValueObjectsExposeExpectedState() {
        Storage storage = new Storage();
        assertEquals(Classifier.STORAGE_SIZE, storage.tree.length);
        assertEquals(Classifier.STORAGE_SIZE, storage.splitters.length);
        assertEquals(2 * Constants.MAX_BUCKETS, storage.bucket_pointers.length);
        assertEquals(Buffers.BUFFER_SIZE * Constants.MAX_BUCKETS, storage.buffers_buffer.length);
        assertEquals(Constants.MAX_BUCKETS, storage.buffers_indices.length);
        assertEquals(Buffers.BUFFER_SIZE, storage.swap_1.length);
        assertEquals(Buffers.BUFFER_SIZE, storage.swap_2.length);
        assertEquals(Buffers.BUFFER_SIZE, storage.overflow.length);
        for (int value : storage.tree) {
            assertEquals(0, value);
        }

        int[] array = Storage.createArray(4);
        assertEquals(4, array.length);
        assertArrayEquals(new int[4], array);

        Increment increment = new Increment(true, 17);
        assertTrue(increment.occupied);
        assertEquals(17, increment.position);
        Increment emptyIncrement = new Increment(false, -3);
        assertFalse(emptyIncrement.occupied);
        assertEquals(-3, emptyIncrement.position);

        PartitionResult result = new PartitionResult(8, true);
        assertEquals(8, result.num_buckets);
        assertTrue(result.equal_buckets);
        PartitionResult other = new PartitionResult(4, false);
        assertEquals(4, other.num_buckets);
        assertFalse(other.equal_buckets);
    }

    @Test
    void sampleParametersCoverAllSizingBranches() {
        assertEquals(1, SampleParameters.log_buckets(Constants.BASE_CASE_SIZE));
        assertEquals(2, SampleParameters.log_buckets(128));
        assertEquals(8, SampleParameters.log_buckets(Constants.SINGLE_LEVEL_THRESHOLD));
        assertEquals(4, SampleParameters.log_buckets(Constants.SINGLE_LEVEL_THRESHOLD + 1));
        assertEquals(6, SampleParameters.log_buckets(100000));
        assertEquals(8, SampleParameters.log_buckets(Constants.TWO_LEVEL_THRESHOLD));
        assertEquals(Constants.LOG_MAX_BUCKETS,
                SampleParameters.log_buckets(Constants.TWO_LEVEL_THRESHOLD + 1));
        assertEquals(Constants.LOG_MAX_BUCKETS, SampleParameters.log_buckets(Integer.MAX_VALUE));

        for (int n : new int[] {1, 31, 32, 128, 1024, 100000, Integer.MAX_VALUE}) {
            assertEquals(Constants.log2(n) / 5, SampleParameters.oversampling_factor(n));
        }

        int[] sizes = {
                Constants.ACTUAL_BASE_CASE_SIZE,
                129,
                256,
                1000,
                Constants.SINGLE_LEVEL_THRESHOLD,
                Constants.SINGLE_LEVEL_THRESHOLD + 1,
                100000,
                Constants.TWO_LEVEL_THRESHOLD,
                Constants.TWO_LEVEL_THRESHOLD + 1
        };
        for (int n : sizes) {
            SampleParameters parameters = new SampleParameters(n);
            assertEquals(1 << SampleParameters.log_buckets(n), parameters.num_buckets);
            assertEquals(Math.max(1, SampleParameters.oversampling_factor(n)), parameters.step);
            assertEquals(parameters.step * parameters.num_buckets - 1, parameters.num_samples);
        }

        for (int n : new int[] {-1, 0, 1, 32, 127, 128, 129, 8192, 8193, 100000, Integer.MAX_VALUE}) {
            SampleParameters.testContracts(n);
        }
    }
}
