package a1;

import benchmark.internal.Benchmark;

public class Identities {
    public static void main(String[] args) {
        int a = args.length - 4;
        int b = a + 7;
        int c = 7 + a;
        int d = -a;
        Benchmark.testSign(1, a - a);
        Benchmark.testSign(2, b - c);
        Benchmark.testSign(3, b - a);
        Benchmark.testSign(4, d + a);
        Benchmark.testSign(5, -d - a);
        Benchmark.testSign(6, (a * 3) - (3 * a));
        Benchmark.testSign(7, a % -1);
    }
}
