package a1;

import benchmark.internal.Benchmark;

public class Radius {
    public static void main(String[] args) {
        int n = args.length;
        int r = n, x = n, y = 0;
        //@ invariant x * x + y * y == r * r
        while (n > 0) {
            int t = x;
            x = -y;
            y = t;
            n = n / 2;
        }
        Benchmark.testSign(1, x * x + y * y - r * r);
    }
}
