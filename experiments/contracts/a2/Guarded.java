package a2;
import benchmark.internal.Benchmark;

public class Guarded {
    //@ requires x >= 0
    //@ ensures result == 2 * x
    static int twice(int x) {
        if (x < 0) return 42;
        x = x + x;
        return x;
    }

    public static void main(String[] args) {
        int n = args.length;
        Benchmark.testSign(1, twice(n) - 2 * n);
        Benchmark.testSign(2, twice(-1));
    }
}
