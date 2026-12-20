package a5;

import benchmark.internal.Benchmark;
import benchmark.objects.V;

public class HeapValues {
    public static void main(String[] args) {
        int a = args.length - 4;
        Benchmark.alloc(1);
        V x = new V(a, 0);
        V alias = x;
        int old = x.n;
        alias.n = a + 2;
        Benchmark.testSign(1, old - a);
        Benchmark.testSign(2, x.n - old);
        Benchmark.alloc(2);
        int[] data = new int[2];
        data[1] = a;
        Benchmark.testSign(3, data[1] - old);
    }
}
