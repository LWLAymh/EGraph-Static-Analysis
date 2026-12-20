package a1;

import benchmark.internal.Benchmark;

public class GhostSteps {
    public static void main(String[] args) {
        int n = args.length;
        int a = 0, b = 0;

        //@ ghost int steps = 0
        //@ update steps = steps + 1
        //@ invariant a == steps
        //@ invariant b == -steps
        while (n > 0) {
            ++a;
            --b;
            --n;
        }
        Benchmark.testSign(1, a + b);
        Benchmark.testSign(2, a + b + 1);
    }
}
