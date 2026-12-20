package a2;
import benchmark.internal.Benchmark;

public class DoubleRec {
    //@ requires n >= 0
    //@ ensures result == 2 * n
    static int twice(int n) {
        if (n == 0) return 0;
        return twice(n - 1) + 2;
    }

    public static void main(String[] args) {
        int n = args.length;
        int y = twice(n);
        Benchmark.testSign(1, y - (n + n));
    }
}
