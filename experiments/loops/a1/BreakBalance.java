package a1;

import benchmark.internal.Benchmark;

public class BreakBalance {
    public static void main(String[] args) {
        int n = args.length;
        int a = 0, b = 0;
        //@ invariant a + b == 0
        while (a < n) {
            ++a;
            if (a == 3) break;
            --b;
        }
        // Normal exit gives 0. Breaking after ++a gives 1.
        Benchmark.testSign(1, a + b);
    }
}
