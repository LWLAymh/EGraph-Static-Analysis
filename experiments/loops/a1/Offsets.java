package a1;

import benchmark.internal.Benchmark;

public class Offsets {
    public static void main(String[] args) {
        int n = args.length;
        int a = 0, b = 0;
        //@ invariant a == i - 1
        //@ invariant b == 1 - i
        for (int i = 1; i <= n; ++i) {
            ++a;
            --b;
        }
        Benchmark.testSign(1, a + b);
    }
}
