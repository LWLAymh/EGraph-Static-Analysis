package a2;
import benchmark.internal.Benchmark;

public class MutualRec {
    //@ requires n >= 0
    //@ ensures result == n + 1
    static int f(int n) {
        if (n <= 0) return 1;
        return g(n - 1) + 2;
    }

    //@ requires n >= 0
    //@ ensures result == n
    static int g(int n) {
        if (n == 0) return 0;
        return f(n - 1);
    }

    public static void main(String[] args) {
        int n = args.length;
        int x = f(n);
        int y = g(n);
        Benchmark.testSign(1, x - n);
        Benchmark.testSign(2, y - n);
    }
}
