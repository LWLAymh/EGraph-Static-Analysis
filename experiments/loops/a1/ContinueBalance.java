package a1;

import benchmark.internal.Benchmark;

public class ContinueBalance {
    public static void main(String[] args) {
        int n = args.length;
        int i = 0, a = 0, b = 0;
        //@ invariant a + b == 0
        while (i < n) {
            i++;
            if (i == 2) continue;
            a += 2;
            b -= 2;
        }
        Benchmark.testSign(1, a + b);
        a = a + 1;
        Benchmark.testSign(2, a + b);
    }
}
