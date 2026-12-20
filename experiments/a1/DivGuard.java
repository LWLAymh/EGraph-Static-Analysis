package a1;

import benchmark.internal.Benchmark;

public class DivGuard {
    public static void main(String[] args) {
        int a = args.length - 4;
        if (a != 0) {
            Benchmark.testSign(1, a / a);
            Benchmark.testSign(2, a % a);
        }
        int n = -7;
        int d = 3;
        Benchmark.testSign(3, n / d);
        Benchmark.testSign(4, n % d);
    }
}
