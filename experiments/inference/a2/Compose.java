package a2;

import benchmark.internal.Benchmark;

public class Compose {
    static int twice(int n) {
        if (n == 0) return 0;
        return twice(n - 1) + 2;
    }

    public static void main(String[] args) {
        int n = args.length;
        int a = 0, b = 0;
        for (int i = 0; i < n; i++) {
            a++;
            b--;
        }
        int balance = a + b;
        int error = twice(n) - 2 * n;
        Benchmark.testSign(1, balance);
        Benchmark.testSign(2, error);
        Benchmark.testSign(3, balance + error);
    }
}
