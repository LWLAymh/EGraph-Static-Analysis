package a1;

import benchmark.internal.Benchmark;

public class AlgebraGuards {
    public static void main(String[] args) {
        int a = args.length - 4;
        int b = a / 3;
        // Truncating division cannot be distributed over addition.
        Benchmark.testSign(1, (a + a) / 3 - (b + b));
        Benchmark.testSign(2, (a / 3) * 3 - a);
        // A remainder must match the divisor and dividend of the quotient.
        Benchmark.testSign(3, (a / 3) * 3 + a % 2 - a);
        // An equality under one guard must not escape the branch.
        int x;
        if (a == 2) x = a + a;
        else x = a;
        Benchmark.testSign(4, x - 2 * a);
        // This equals 2^32 * a over integers, or zero with --overflow.
        Benchmark.testSign(5, (a * 2147483647 + a) - a * (-2147483648));
        if (a != 0) {
            int n = a + 5;
            Benchmark.testSign(6, (n % a + a * (n / a)) - n);
        }
    }
}
