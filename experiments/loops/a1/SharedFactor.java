package a1;

import benchmark.internal.Benchmark;

public class SharedFactor {
    public static void main(String[] args) {
        int n = args.length;
        int x = 1, y = n + 1, z = n + 2;
        int a = y, b = z;
        //@ invariant x * y == a
        //@ invariant x * z == b
        while (n > 0) {
            x = x + 1;
            a = a + y;
            b = b + z;
            n = n / 2;
        }
        Benchmark.testSign(1, a * z - b * y);
    }
}
