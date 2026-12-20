# EGraph Static Analysis

[English](README.md) · [快速上手](#快速上手) · [实验结果](#实验结果) · [分析架构](docs/architecture.md) · [示例程序](experiments)

**如果连 `a` 的正负都不知道，静态分析器还能确定 `a - a` 的值吗？** 只要知道两次读取的是同一个值，就能证明结果一定为零。

本项目在 [sa-lab-handout](https://github.com/Flying2019/sa-lab-handout) 的 Lab A 基础上，为 Java 17 整数符号分析和指针分析加入了 **E-graph（等价图）**。分析器沿 [Tai-e](https://github.com/pascal-lab/Tai-e) 的中间表示（IR）跟踪赋值、函数调用和堆读写中的等式。遇到循环合流或递归调用时，还可以通过用户提供的循环不变量和函数契约，验证并保留容易丢失的关系。

在 A1–A5 的 75 个公开程序中，开启 E-graph 后，**258 个查询中有 20 个更精确**。验证循环注解后，又有 **2 个**指针查询得到改善。基线和扩展版的课程得分都是 **150/150**。[为什么满分后还要对比查询集合？](#实验结果)

## 快速上手

### 运行一个完整的分析示例

需要 Git、Python 3.10+ 和 JDK 17。确保终端能找到 `java` 和 `javac`。如果系统使用 `python3`，请替换命令中的 `python`。

```sh
git clone https://github.com/LWLAymh/EGraph-Static-Analysis.git
cd EGraph-Static-Analysis
python tools/build.py
python tools/compare.py --case experiments/a1/Identities.java
```

[构建脚本](tools/build.py) 将[固定版本的课程框架](docs/upstream.md) 导出到 `build/handout/`，复制分析器源码，再调用框架自带的 Gradle Wrapper。首次构建需要访问 GitHub 和 Gradle 依赖源。修改 `src/` 下的 Java 源码后重新运行构建脚本即可。`build/` 里的文件由脚本生成。

[Identities.java](experiments/a1/Identities.java) 的前三个查询用到了下面这几行。

```java
int a = args.length - 4;
int b = a + 7;
int c = 7 + a;
Benchmark.testSign(1, a - a);
Benchmark.testSign(2, b - c);
Benchmark.testSign(3, b - a);
```

终端输出的前三条变化如下。

```text
Program | Query | Before | After | Change
a1-Identities | 1 | +-0 | 0 | narrower
a1-Identities | 2 | +-0 | 0 | narrower
a1-Identities | 3 | +-0 | + | narrower
```

`+-0` 表示正数、负数、零都有可能。对于查询 2，E-graph 把 `a + 7` 和 `7 + a` 放进同一个等价类，所以它们的差为零。对于查询 3，减去 `a` 后只剩常量 7，所以输出 `+`。

<details>
<summary>只用 JDK 体验等式推理</summary>

在仓库根目录运行[独立示例](src/test/java/pku/EGraphDemo.java)，无需下载课程框架，也不依赖 Python 或 Gradle。

```sh
javac --release 17 -encoding UTF-8 -d build/demo src/main/java/pku/IntEGraph.java src/test/java/pku/EGraphDemo.java
java -cp build/demo pku.EGraphDemo
```

预期输出 6 行 `PASS`。最后一项检查确保分析器不会把 `(a+a)/3` 和 `a/3+a/3` 合并，因为 Java 整数除法向零截断。

</details>

<details>
<summary>复用本地课程仓库或离线构建</summary>

用 `python tools/build.py --source ../sa-lab-handout` 可以从本地 Git 仓库读取固定版本，脚本不会修改原仓库。首次离线构建还需要加 `--offline`，并提前缓存 Gradle 和所需依赖。框架已经导出后，直接运行 `python tools/build.py --offline` 即可。

</details>

## 用注解验证跨控制流的等式

### 循环不变量

[Balance](experiments/loops/a1/Balance.java) 中的两个计数器向相反方向变化。只知道它们各自的符号，无法确定它们的和。

```java
int n = args.length;
int a = 0, b = 0;
//@ invariant a + b == 0
for (int i = 1; i <= n; ++i) {
    a = a + 1;
    b = b - 1;
}
int c = a + b;
```

```sh
python tools/compare.py --loops verify --case experiments/loops/a1/Balance.java
```

验证器先检查循环入口，再检查包括 `continue` 在内的每条回边。验证通过后，分析器在正常出口利用 `a == -b`，把 `c` 的符号从 `+-0` 收窄为 `0`。通过 `break` 提前退出的路径保留自己的状态。如果计数器取值有限，还可以写 `//@ invariant i in {0,1,2}`，区分不同迭代中的对象和指针。

建议使用 `--loops verify`。**`--loops assume` 会直接信任注解，错误注解可能产生错误结论。** 支持的循环形式、等式和有限集合写法见[循环不变量指南](docs/loops.md)。

### 直接递归与互递归

[直接递归示例](experiments/contracts/a2/DoubleRec.java) 用前置条件约束实参，用后置条件描述正常返回值。

```java
//@ requires n >= 0
//@ ensures result == 2 * n
static int twice(int n) {
    if (n == 0) return 0;
    return twice(n - 1) + 2;
}
```

```sh
python tools/compare.py --contracts --case experiments/contracts/a2/DoubleRec.java
python tools/compare.py --contracts --case experiments/contracts/a2/MutualRec.java
```

在基例上，验证器检查 `0 == 2 * 0`。在递归路径上，由 `n >= 0` 和 `n != 0` 推出 `n - 1 >= 0`，这时才能使用递归假设。剩下的证明目标是 `2 * (n - 1) + 2 == 2 * n`。当调用方令 `n = args.length` 时，就能推出 `twice(n) - (n + n) == 0`。

对于[互递归](experiments/contracts/a2/MutualRec.java)，验证器会检查整组函数之间的证明依赖。某个契约失败时，依赖它的契约也会被撤销。契约只保证**满足前置条件且正常返回时**的等式，不证明递归终止。可达性和堆副作用仍由原来的工作列表算法处理。详见[函数契约指南](docs/contracts.md)。

### 看懂验证结果

| 状态 | 含义 |
| --- | --- |
| `VERIFIED` | 证明通过。每个调用点仍需单独检查实参是否满足前置条件。 |
| `UNKNOWN` | 证明受阻。分析器忽略这项注解，报告第一个未解决的目标或原因。 |
| `SKIPPED` | `main` 中某次调用无法使用已验证的契约，该调用保留普通分析结果。 |

把 `Balance` 的不变量改为 `a - b == 0`，可以看到下面的诊断。

```text
INVARIANT 11 UNKNOWN preservation | candidate [a - b == 0] | goal b@head + 1 == b@head - 1 | reduced [0 == 2]
```

执行一次循环体后，两个计数器的差会增加 2，因此保持性验证卡在 `0 == 2`。诊断直接展示符号推理中的待证等式。验证器不搜索具体反例，也不使用 SMT 求解器。

## 实验结果

每个程序只编译一次，再由两个独立的 JVM 运行同一个分析器 JAR。一个查询可能返回符号集合或对象分配点集合。只有新集合是旧集合的**真子集**时，才记为精度提升。集合扩大或两者互不包含都记为退化。课程评分允许答案落在一定范围内，所以相同的分数仍可能对应不同的分析精度。

| 对照实验 | 程序数 | 查询数 | 更精确 | 不变 | 退化 |
| --- | ---: | ---: | ---: | ---: | ---: |
| 公开 A1–A5 · 开启 E-graph | 75 | 258 | **20** | 238 | 0 |
| 公开 A1–A5 · 增加循环验证 | 75 | 258 | **2** | 256 | 0 |
| 公开 A1–A5 · 增加契约验证 | 75 | 258 | 0 | 258 | 0 |
| 等式专项 · 开启 E-graph | 8 | 42 | **35** | 7 | 0 |
| 循环专项 · 增加循环验证 | 6 | 8 | **7** | 1 | 0 |
| 契约专项 · 增加契约验证 | 4 | 6 | **4** | 2 | 0 |

“开启 E-graph”对比本项目联合分析器关闭和开启等式推理的结果。“增加验证”的两次运行都开启 E-graph，只有第二次读取注解。公开集额外提升的两处来自 `LoopAllocation`，查询 2 和 3 的指向集合都由 `{1,2}` 缩小为 `{2}`。同时启用两种验证时，公开集的增益仍为这两处。专项示例按具体规则设计，单独统计。详见[分项数据与实验限制](docs/evaluation.md)。

在仓库根目录运行公开测试。最后一条同时启用两种验证。

```sh
python tools/compare.py --report results/public.json
python tools/compare.py --loops verify --report results/loops-verify-public.json
python tools/compare.py --contracts --report results/contracts-public.json
python tools/compare.py --loops verify --contracts --jobs 4 --report results/combined-public.json
```

运行三组专项示例和回归测试。

```sh
python tools/compare.py --extra --report results/extra.json
python tools/compare.py --loops verify --extra --report results/loops-verify.json
python tools/compare.py --contracts --extra --report results/contracts.json
```

```sh
python tools/test_loops.py
python tools/test_contracts.py
```

内存有限时可用 `--jobs 1` 串行运行。JSON 报告包含汇总数据和每个程序的 `before`、`after` 查询结果。出现退化或启用扩展后的答案超出预期范围时，对比脚本返回非零退出码。

## 添加自己的测试

1. 复制一份[示例程序](experiments)和同名 `.out` 文件。按课程类型放在名为 `a1` 到 `a5` 的目录中，确保公开类名与文件名一致。
2. 给每个 `Benchmark.testSign` 或 `Benchmark.test` 查询分配唯一编号。在 `.out` 中逐行写入预期答案或允许的范围，例如 `1: 0`。
3. 运行 `python tools/compare.py --case path/to/a2/Example.java`，按需添加验证参数。使用外部注解时，可在 `--case` 后加 `--loops verify --hints file.inv` 或 `--contracts --spec file.spec`。公开实验通过[独立注解文件](experiments/hints)保持原测试不变。

## 代码阅读路线

| 文件 | 主要职责 |
| --- | --- |
| [MySolver.java](src/main/java/pku/MySolver.java) | 从 `CombinedAnalysis.solve` 读到 `step_joint` 和 `propagate`。工作列表记录最近三个调用点，合流整数符号、对象引用和堆状态。 |
| [IntEGraph.java](src/main/java/pku/IntEGraph.java) | 复用表达式节点、合并等价类、重建父节点，并用有界多项式规范化判断等价。 |
| [LoopHint.java](src/main/java/pku/LoopHint.java) · [InvariantVerifier.java](src/main/java/pku/InvariantVerifier.java) | 定位循环头，验证初始条件和保持性，提供出口等式或按计数器取值区分状态。 |
| [FunctionContract.java](src/main/java/pku/FunctionContract.java) · [ContractVerifier.java](src/main/java/pku/ContractVerifier.java) | 保存形参入口值，检查每个正常返回点，维护契约之间的证明依赖。 |
| [Expr.java](src/main/java/pku/Expr.java) · [EGraphGuards.java](src/main/java/pku/EGraphGuards.java) | 解析注解中的表达式，在验证时隔离不同路径的条件。 |
| [compare.py](tools/compare.py) | 准备输入、执行两次分析、评分和保存报告。 |

## 适用范围与来源

分析器面向 Lab A 的 Java 子集。循环验证支持 `main` 中可唯一定位的简单循环。契约支持方法名唯一、参数均为 `int` 的 `static int` 方法，每个方法可声明一条返回等式。遇到不支持的控制流或超过证明预算时，验证器可能返回 `UNKNOWN`。多项式系数遵循 Java `int` 回绕语义，底层符号分析对未知操作数溢出的处理仍有限制。详见[分析架构与限制](docs/architecture.md)。

设计参考了 Willsey 等人的 [*egg: Fast and Extensible Equality Saturation*](https://doi.org/10.1145/3434304) 和 [egg 源码](https://github.com/egraphs-good/egg)。等式引擎使用 Java 实现。仓库包含 Lab A 求解器、扩展和专项示例，课程框架与评分器由构建脚本单独获取。详见[上游项目和归属说明](docs/upstream.md)。
