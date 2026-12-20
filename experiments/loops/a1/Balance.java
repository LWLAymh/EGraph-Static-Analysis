package a1;

import benchmark.internal.Benchmark;

public class Balance {
    public static void main(String[] args) {
        int n = args.length;
        int a = 0;
        int b = 0;
        //@ invariant a + b == 0
        for (int i = 1; i <= n; ++i) {
            a = a + 1;
            b = b - 1;
        }
        int c = a + b;
        Benchmark.testSign(1, c);
        Benchmark.testSign(2, c + 1);
    }
}
