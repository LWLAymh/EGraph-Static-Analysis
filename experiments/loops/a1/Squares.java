package a1;

import benchmark.internal.Benchmark;

public class Squares {
    public static void main(String[] args) {
        int n = args.length;
        int square = 0, i = 0;
        //@ invariant square == i * i
        while (i < n) {
            square = square + 2 * i + 1;
            ++i;
        }
        Benchmark.testSign(1, square - i * i);
    }
}
