package a1;

import benchmark.internal.Benchmark;

public class GhostSquares {
    public static void main(String[] args) {
        int n = args.length;
        int x = 0, y = 0;

        //@ ghost int k = 0
        //@ update k = k + 1
        //@ invariant x == 2 * k
        //@ invariant y == k * k
        while (n > 0) {
            y = y + x + 1;
            x += 2;
            n /= 2;
        }

        int answer = 1;
        if (x * x != 4 * y) answer = -1;
        Benchmark.testSign(1, answer);
    }
}
