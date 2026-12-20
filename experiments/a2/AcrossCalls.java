package a2;

import benchmark.internal.Benchmark;

public class AcrossCalls {
    public static void main(String[] args) {
        int a = args.length - 4;
        int b = plus(a);
        int c = plus(a + 2);
        Benchmark.testSign(1, b - a);
        Benchmark.testSign(2, b - (a + 3));
        Benchmark.testSign(3, c - (a + 2));
    }

    static int plus(int x) {
        return x + 3;
    }
}
