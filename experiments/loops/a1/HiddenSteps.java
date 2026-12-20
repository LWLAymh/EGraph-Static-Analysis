package a1;

import benchmark.internal.Benchmark;

public class HiddenSteps {
    public static void main(String[] args) {
        int n = args.length;
        int x = 0, y = 0;
        //@ invariant x * x == 4 * y
        while (n > 0) {
            y = y + x + 1;
            x = x + 2;
            n = n / 2;
        }
        Benchmark.testSign(1, x * x - 4 * y);
    }
}
