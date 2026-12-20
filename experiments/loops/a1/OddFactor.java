package a1;

import benchmark.internal.Benchmark;

public class OddFactor {
    public static void main(String[] args) {
        int n = args.length;
        int x = 0, y = 0;
        //@ invariant 3 * x == 3 * y
        while (n > 0) {
            x = x + 1;
            y = y + 1;
            n = n / 2;
        }
        Benchmark.testSign(1, x - y);
    }
}
