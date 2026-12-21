# Phase 4 · 用 E-graph 验证递归函数契约

[回到项目](../README_zh.md) · [循环不变量](loops.md) · [直接递归](../experiments/contracts/a2/DoubleRec.java) · [互递归](../experiments/contracts/a2/MutualRec.java)

## 先跑一个例子

在仓库根目录使用 JDK 17 和 Python 3.10+。已经构建过且有 Gradle 缓存时，第一行可加 `--offline`。

```sh
python tools/build.py
python tools/compare.py --polynomial on --contracts --case experiments/contracts/a2/DoubleRec.java
```

```java
//@ ensures result == 2 * n
static int twice(int n) {
    if (n == 0) return 0;
    return twice(n - 1) + 2;
}
```

调用方令 `n = args.length`，查询 `twice(n) - (n + n)` 的符号。两次分析都启用 E-graph，只有第二次使用函数契约。

```text
a2-DoubleRec CONTRACT twice VERIFIED
a2-DoubleRec | 1 | +-0 | 0 | narrower
```

## 验证器怎样证明 twice

1. 为形参建入口符号 `n@entry`。这个函数没有前置条件。如果函数体改写了形参，后置条件里的名字仍指入口值。
2. 在基例路径，条件 `n == 0` 让后置条件右侧化为 `2 * 0`，与实际返回值 `0` 属于同一个 E-class。
3. 在另一路径，内层调用没有前置条件，可以直接应用递归假设。无需推导 `n` 的取值范围。
4. 用 `2 * (n - 1)` 表示内层调用的正常返回值。当前层要证明 `2 * (n - 1) + 2 == 2 * n`。两边的 Java 32 位整数多项式规范化到同一个 E-class。
5. 回到主分析，将实参 `args.length` 代入返回等式并消掉差值。即使工作列表算法最早只发现了返回零的基例，调用方也保留通用表达式 `2 * n`。

验证的是**部分正确性**。对任意满足前置条件的输入，只要函数正常返回，返回等式就成立。证明可按有限正常调用树的高度归纳，无需假设每次递归都终止。原分析没有发现正常出口时，契约也不会创建出口。

## 只用等式描述前置条件

```java
//@ requires a == b
//@ requires a + 2 == 0
//@ ensures result == -4
static int sum(int a, int b) {
    return a + b;
}
```

- **验证函数体**。在独立的证明图里合并 `a` 和 `b`，再合并 `a + 2` 和 `0`。加减移项得到 `a == -2`，所以 `b` 也等于 `-2`。默认使用数学整数。启用 `--overflow` 后，不能从 `2*a == 2*b` 约去因子 2。
- **调用函数**。用实参替换入口形参，逐项检查等式两边是否已经属于同一个 E-class。只有全部满足才使用返回等式。例如 `sum(-2, -2)` 可以使用契约，`sum(1, 1)` 在第二条等式上得到 `3 == 0`，回退到普通调用分析。调用点不会把待证等式当成事实写进图中。
- **递归调用**。[Accumulator](../experiments/contracts/a2/Accumulator.java) 要求 `n + acc == 0`。实参代入后，`(n - 1) + (acc + 1)` 与 `n + acc` 等价，递归前置条件成立。如果把累加量改成 2，就无法证明这一步。
- **分支隔离**。只有等式成立的边会在独立图副本中合并两个值。普通 Java 代码仍可使用大小比较。验证器能判定常量比较和同一等价类之间的比较，其他大小比较会保留两个分支，不推导上下界。

## 互递归与错误定位

[MutualRec](../experiments/contracts/a2/MutualRec.java) 同时声明 `f(n) == n + 1` 与 `g(n) == n`，两者都不需要前置条件。检查 `f` 的递归分支时使用 `g(n-1) + 2 == n + 1`，检查 `g` 时使用 `f(n-1) == n`。两个函数的基例仍须分别验证。所有证明完成后，验证器沿调用依赖反向撤销失败的契约，直到剩余契约的所有依赖均已通过。

把 `f` 的基例从 `return 1` 改成 `return 2`，会看到类似输出。行号随源文件变化。

```text
CONTRACT f UNKNOWN return line 7 | goal 2 == 1
CONTRACT g UNKNOWN dependency f
```

- `UNKNOWN` 给出第一个无法证明的目标、前置条件或依赖。开启多项式优化时，非平凡多项式目标还会尽量显示 `reduced [...]`。它不判定存在反例，也不搜索输入。
- `VERIFIED` 表示函数体通过条件化验证。每个调用点仍须检查实参。在 [Guarded](../experiments/contracts/a2/Guarded.java) 中，`twice(-1, 0)` 不满足 `x == y`，它的实际返回值为 42，直接套用等式会错误地得到 -2。此时主入口的诊断包含 `CONTRACT_CALL twice SKIPPED` 和 `goal -1 == 0`，保留普通分析的正号。为减少重复输出，只报告在 `main` 中曾跳过的调用点。
- [回归测试](../tools/test_contracts.py) 会临时生成这些错误版本，核对被拒绝后每个查询都与原分析一致。

## 支持范围

- 注释放在方法声明上方，每行一个条件。支持 `require`、`requires`、`ensure`、`ensures`，行末分号可选。方法名在应用类中须唯一，声明行须含方法名和左括号。仅支持 `static int` 方法，所有形参均为 `int`。
- 零或多条前置条件按“且”组合。每条必须为 `表达式 == 表达式`。使用 `!=`、`<`、`<=`、`>` 或 `>=` 会使整个契约返回 `UNKNOWN`。恰好一条后置条件 `result == 表达式`，支持入口形参、整数常量、括号、加减乘和一元负号。
- 前置条件只作用于当前契约的证明图。等式与主分析共享 `--overflow` 设置。没有 SMT、具体输入枚举或反例回放。
- 在主分析中，调用前置条件只使用可用的 E-graph 项和已知常量。无法从这些事实证明的情况会回退。函数内的符号和指针查询、调用上下文、堆写及正常返回可达性仍由原 worklist 处理。契约不描述堆、异常或终止性。
- 验证器逐条检查可达的前向 IR 路径。遇到方法体内回边、异常处理器、不支持的跳转或超过 4096 步的验证预算会返回 `UNKNOWN`。没有契约的调用、无法证明前置条件的调用及未建模的整数定义产生独立未知项。每次这样的调用都会获得新符号，因此同一个返回值 `z` 仍能证明 `z-z == 0`，两次独立调用的差则未必为零。只有成功使用过的契约才形成证明依赖。可以在同一程序的 `main` 使用 `--loops verify`。目前不在被验证方法的循环中嵌套不变量证明。

## 复现实验

```sh
python tools/compare.py --polynomial on --contracts --extra --report results/contracts.json
python tools/compare.py --polynomial on --contracts --report results/contracts-public.json
python tools/test_contracts.py
```

| 程序 | 查询 | 普通 E-graph | 启用契约 |
| --- | --- | --- | --- |
| DoubleRec | `twice(n) - (n+n)` | `+-0` | `0` |
| Accumulator | `add(n, -n)` | `+-0` | `0` |
| MutualRec | `f(n) - n` | `+-0` | `+` |
| MutualRec | `g(n) - n` | `+-0` | `0` |
| Guarded | 两个调用 | `0`、`+` | `0`、`+` |

提交 `aa6661e` 的手写契约实验中，专项 4 个程序共 6 个查询，4 个收窄，2 个不变。A1–A5 公开集共 75 个程序、258 个查询，给其中 5 个程序提供的 12 个函数契约均验证通过。公开集没有额外收窄或退化，所有查询均通过课程评分范围。

公开用例用 [外部声明](../experiments/hints/a2/RecursiveCallRoutes.spec) 保持源文件不变。文件每行形如 `recurse: ensures result == seed`。在 `--contracts --case 文件.java` 后追加 `--spec 文件.spec` 可覆盖行内注释。未开启 `--contracts` 时不读取声明。使用自定义程序时要提供同名 `.out` 文件，遵循课程目录和查询格式。

## 代码入口

- [compare.py](../tools/compare.py) 在编译丢失注释前从源文件提取契约，将声明文件路径通过 `-Dpku.contracts` 传给分析器。
- [FunctionContract.java](../src/main/java/pku/FunctionContract.java) 解析签名、代入实参并撤销不成立的依赖。[Expr.java](../src/main/java/pku/Expr.java) 与循环验证器共用整数表达式文法。
- [ContractVerifier.java](../src/main/java/pku/ContractVerifier.java) 遍历函数 IR 并检查每个正常返回。[IntEGraph.java](../src/main/java/pku/IntEGraph.java) 提供局部等式合并与分支复制。
- [MySolver.java](../src/main/java/pku/MySolver.java) 的 `CombinedAnalysis.solve` 加载验证通过的声明，`call_joint` 在普通出口可用后实例化返回等式。
