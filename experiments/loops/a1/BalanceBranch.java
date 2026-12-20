package a1;

import benchmark.internal.Benchmark;

public class BalanceBranch {
    public static void main(String[] args) {
        int n = args.length;
        int a = 0, b = 0;
        //@ invariant a + b == 0
        while (a < n) {
            a++;
            b--;
        }
        int answer = 1;
        if (a + b != 0) answer = -1;
        Benchmark.testSign(1, answer);
    }
}
