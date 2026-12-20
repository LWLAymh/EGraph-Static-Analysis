package a2;
import benchmark.internal.Benchmark;

public class Accumulator {
    //@ require n + acc == 0
    //@ ensure result == 0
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
