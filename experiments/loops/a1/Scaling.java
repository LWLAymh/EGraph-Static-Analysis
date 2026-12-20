package a1;

import benchmark.internal.Benchmark;

public class Scaling {
    public static void main(String[] args) {
        int n = args.length;
        int area = 1, volume = 1;
        //@ invariant area * area * area == volume * volume
        while (n > 0) {
            area = area * n * n;
            volume = volume * n * n * n;
            n = n / 2;
        }
        Benchmark.testSign(1, area * area * area - volume * volume);
    }
}
