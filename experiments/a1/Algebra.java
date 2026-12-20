package a1;

import benchmark.internal.Benchmark;

public class Algebra {
    public static void main(String[] args) {
        int a = args.length - 4;
        int b = a / 3;
        int c = a % 5;
        Benchmark.testSign(1, ((a + b) + c) - (a + (b + c)));
        Benchmark.testSign(2, ((a * b) * c) - (a * (b * c)));
        Benchmark.testSign(3, a * (b + c) - (a * b + a * c));
        Benchmark.testSign(4, (a * b - a * c) - a * (b - c));
        Benchmark.testSign(5, (a - b) - (a + (-b)));
        Benchmark.testSign(6, (a + a) - 2 * a);
        Benchmark.testSign(7, (3 * a + 2 * a) - 5 * a);
        Benchmark.testSign(8, a * (-1) - (-a));
        Benchmark.testSign(9, (-a) * (-b) - a * b);
        Benchmark.testSign(10, (a / 3 * 3 + a % 3) - a);
        Benchmark.testSign(11, (a + b) * (a - b) - (a * a - b * b));
        Benchmark.testSign(12, (a * b + b * a) - 2 * (a * b) + 1);
    }
}
