package de.wiesler;

import org.openjdk.jmh.annotations.Benchmark;
import org.openjdk.jmh.annotations.BenchmarkMode;
import org.openjdk.jmh.annotations.Fork;
import org.openjdk.jmh.annotations.Level;
import org.openjdk.jmh.annotations.Measurement;
import org.openjdk.jmh.annotations.Mode;
import org.openjdk.jmh.annotations.OutputTimeUnit;
import org.openjdk.jmh.annotations.Param;
import org.openjdk.jmh.annotations.Scope;
import org.openjdk.jmh.annotations.Setup;
import org.openjdk.jmh.annotations.State;
import org.openjdk.jmh.annotations.Warmup;
import org.openjdk.jmh.infra.Blackhole;

import java.util.Arrays;
import java.util.Random;
import java.util.concurrent.TimeUnit;

@BenchmarkMode(Mode.AverageTime)
@OutputTimeUnit(TimeUnit.MILLISECONDS)
@Warmup(iterations = 2, time = 500, timeUnit = TimeUnit.MILLISECONDS)
@Measurement(iterations = 3, time = 500, timeUnit = TimeUnit.MILLISECONDS)
@Fork(1)
@State(Scope.Thread)
public class SorterBenchmark {

    @Param({"1000", "100000", "1000000"})
    public int size;

    @Param({"random", "duplicates", "sorted", "all-equal"})
    public String pattern;

    private int[] input;
    private int[] work;

    @Setup(Level.Trial)
    public void setupTrial() {
        input = new int[size];
        work = new int[size];
        Random random = new Random(42L);

        switch (pattern) {
            case "random":
                for (int i = 0; i < input.length; i++) {
                    input[i] = random.nextInt();
                }
                break;
            case "duplicates":
                for (int i = 0; i < input.length; i++) {
                    input[i] = (i * 31) % 17;
                }
                break;
            case "sorted":
                for (int i = 0; i < input.length; i++) {
                    input[i] = i;
                }
                break;
            case "all-equal":
                Arrays.fill(input, 17);
                break;
            default:
                throw new IllegalArgumentException("Unknown input pattern: " + pattern);
        }
    }

    @Setup(Level.Invocation)
    public void resetInput() {
        System.arraycopy(input, 0, work, 0, input.length);
    }

    @Benchmark
    public void sorter(Blackhole blackhole) {
        Sorter.sort(work);
        blackhole.consume(work);
    }

    @Benchmark
    public void arraysSort(Blackhole blackhole) {
        Arrays.sort(work);
        blackhole.consume(work);
    }
}
