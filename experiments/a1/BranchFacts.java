package a1;

import benchmark.internal.Benchmark;

public class BranchFacts {
    public static void main(String[] args) {
        int a = args.length - 4;
        int v;
        if (a == 2) {
            v = a - 2;
        } else {
            v = 0;
        }
        Benchmark.testSign(1, v);
        // Equality on one branch must not leak to the other.
        Benchmark.testSign(2, a - 2);
        int b;
        if (a > 0) b = a;
        else b = a + 1;
        Benchmark.testSign(3, b - a);
        Benchmark.testSign(4, b - b);
    }
}
