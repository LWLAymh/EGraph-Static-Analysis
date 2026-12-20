package a1;

import benchmark.internal.Benchmark;

public class Versions {
    public static void main(String[] args) {
        int a = args.length - 4;
        int before = a;
        a = a + 1;
        Benchmark.testSign(1, a - before);
        int i = 0;
        int last = 0;
        while (i < args.length) {
            last = i;
            i = i + 1;
        }
        // The previous iteration's value is not necessarily the current one.
        Benchmark.testSign(2, i - last);
        Benchmark.testSign(3, i - i);
    }
}
