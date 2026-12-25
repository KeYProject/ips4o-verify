package de.wiesler;

import org.junit.jupiter.api.Test;

import java.lang.reflect.Field;
import java.lang.reflect.Method;

import static org.junit.jupiter.api.Assertions.assertFalse;
import static org.junit.jupiter.api.Assertions.assertTrue;

// The private predicates back defensive contract checks. Some of their false
// branches require synthetic inputs, so they are exercised directly here.
public class ContractPredicateTest {

    @Test
    void logContractPredicateRejectsViolations() throws Exception {
        Method predicate = Constants.class.getDeclaredMethod("testLogContract", int.class, int.class);
        predicate.setAccessible(true);

        assertTrue(invokeBoolean(predicate, null, 3, 1));
        assertTrue(invokeBoolean(predicate, null, Integer.MAX_VALUE, 30));
        assertFalse(invokeBoolean(predicate, null, 1, -1));
        assertFalse(invokeBoolean(predicate, null, 1, 31));
        assertFalse(invokeBoolean(predicate, null, 1, 1));
        assertFalse(invokeBoolean(predicate, null, 4, 1));
    }

    @Test
    void blockAlignedContractPredicateRejectsViolations() throws Exception {
        Method predicate = Buffers.class.getDeclaredMethod(
                "testBlockAlignedContract", int.class, int.class
        );
        predicate.setAccessible(true);

        assertTrue(invokeBoolean(predicate, null, 1, Buffers.BUFFER_SIZE));
        assertFalse(invokeBoolean(predicate, null, 0, 1));
        assertFalse(invokeBoolean(predicate, null, Buffers.BUFFER_SIZE + 1, Buffers.BUFFER_SIZE));
        assertFalse(invokeBoolean(predicate, null, 0, Buffers.BUFFER_SIZE));
    }

    @Test
    void sampleParametersContractPredicateRejectsViolations() throws Exception {
        Method predicate = SampleParameters.class.getDeclaredMethod(
                "isValidForLen", SampleParameters.class, int.class
        );
        predicate.setAccessible(true);

        SampleParameters tooFewSamples = new SampleParameters(Constants.BASE_CASE_SIZE);
        assertFalse(invokeBoolean(predicate, null, tooFewSamples, Constants.BASE_CASE_SIZE));

        SampleParameters valid = new SampleParameters(128);
        assertTrue(invokeBoolean(predicate, null, valid, 128));
        assertFalse(invokeBoolean(predicate, null, valid, 1));

        SampleParameters zeroStep = withField(128, "step", 0);
        assertFalse(invokeBoolean(predicate, null, zeroStep, 100));

        SampleParameters oneBucket = withField(128, "num_buckets", 1);
        assertFalse(invokeBoolean(predicate, null, oneBucket, 100));

        SampleParameters tooManyBuckets = withField(128, "num_buckets", Constants.MAX_BUCKETS + 1);
        assertFalse(invokeBoolean(predicate, null, tooManyBuckets, 2000));

        SampleParameters oddBuckets = withField(128, "num_buckets", 3);
        assertFalse(invokeBoolean(predicate, null, oddBuckets, 2000));

        SampleParameters inconsistentStep = withField(128, "step", 2);
        assertFalse(invokeBoolean(predicate, null, inconsistentStep, 2000));
    }

    private static SampleParameters withField(int n, String name, int value) throws Exception {
        SampleParameters parameters = new SampleParameters(n);
        Field field = SampleParameters.class.getDeclaredField(name);
        field.setAccessible(true);
        field.setInt(parameters, value);
        return parameters;
    }

    private static boolean invokeBoolean(Method method, Object target, Object... args) throws Exception {
        return (Boolean) method.invoke(target, args);
    }
}
