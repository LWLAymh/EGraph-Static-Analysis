package a2;
import benchmark.internal.Benchmark;

public class Accumulator {
    //@ require n >= 0
    //@ ensure result == n + acc
    static int add(int n, int acc) {
        if (n == 0) return acc;
        acc = acc + 1;
        return add(n - 1, acc);
    }

    public static void main(String[] args) {
        int n = args.length;
        int y = add(n, -n);
        Benchmark.testSign(1, y);
    }
}
