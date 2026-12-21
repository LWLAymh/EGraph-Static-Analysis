# EGraph Static Analysis

[English](README.md) · [快速上手](#快速上手) · [自动推导](#自动推导) · [手写 ghost](#手写-ghost-变量) · [实验结果](#实验结果) · [分析架构](docs/architecture.md)

[文字报告（PDF）](report.pdf) · [幻灯片（PDF）](slides.pdf) · [报告原文](docs/technical-report.md) · [逐条实验结果](docs/experimental-results.csv)

本项目在 [sa-lab-handout](https://github.com/Flying2019/sa-lab-handout) 的 Lab A 基础上，用 **E-graph（等价图）** 提高符号分析和指针分析的精度。分析器用 Java 17 编写，处理 [Tai-e](https://github.com/pascal-lab/Tai-e) 生成的中间表示。

假设完全不知道 `a` 是正数、负数还是零，能确定 `(a + 7) - (7 + a)` 的结果吗？单看两边的符号很难判断。E-graph 利用交换律把两个和放进同一个等价类，因此能证明它们的差**一定为零**。

分析器在赋值、函数调用和堆读取之间跟踪等式，支持**自动推导循环不变量和递归函数摘要**，也能用同一套等式引擎验证手写注解。证明过程不依赖 SMT 求解器。

在 67 个自建符号查询中，达到参考下界的查询从基线的 **11 个**增加到自动推导的 **63 个**。加入手写标注后，分析器还能证明一个涉及平方关系的查询，达到 **64 个**。详见[实验结果](#实验结果)。

## 快速上手

准备 Git、Python 3.10+ 和 JDK 17，确认终端能够运行 `java` 和 `javac`。如果本机的 Python 命令叫 `python3`，请替换下面的 `python`。

```sh
git clone https://github.com/LWLAymh/EGraph-Static-Analysis.git
cd EGraph-Static-Analysis
python tools/build.py
python tools/compare.py --case experiments/a1/Identities.java
```

[构建脚本](tools/build.py) 将[固定版本的课程框架](docs/upstream.md) 导出到 `build/handout/`，使用框架自带的 Gradle Wrapper 构建分析器。首次构建需要访问 GitHub 和 Gradle 依赖源。请修改 `src/` 中的 Java 文件，修改后重新构建。`build/` 中的文件由脚本生成。 评测时会核对源文件、框架和 JAR 的哈希。若提示产物过期，运行 `python tools/build.py --offline` 重新构建。

[Identities.java](experiments/a1/Identities.java) 先执行 `a = args.length - 4`、`b = a + 7` 和 `c = 7 + a`。其中 6 个查询变得更精确。第 7 个查询是 `a % -1`，区间分析已经可以得到 `0`。前三个查询可以这样理解。

| 查询 | 关闭 E-graph | 开启 E-graph | 推理依据 |
| --- | --- | --- | --- |
| `a - a` | `+-0` | `0` | 两次读取的是同一个值。 |
| `b - c` | `+-0` | `0` | 交换加法的两个操作数不改变结果。 |
| `b - a` | `+-0` | `+` | 消去 `a` 后只剩常量 7。 |

`+-0` 表示正、负、零都有可能。排除部分可能性后，分析器就能给出更小的答案集合。

<details>
<summary>只用 JDK 体验等式推理</summary>

在仓库根目录运行[独立示例](src/test/java/pku/EGraphDemo.java)，无需下载课程框架，也不依赖 Python 或 Gradle。

```sh
javac --release 17 -encoding UTF-8 -d build/demo src/main/java/pku/IntEGraph.java src/test/java/pku/EGraphDemo.java
java -cp build/demo pku.EGraphDemo
```

预期输出 6 行 `PASS`，中间可能穿插饱和预算提示。最后一项检查确保分析器不会把 `(a+a)/3` 和 `a/3+a/3` 合并，因为 Java 整数除法向零截断。

</details>

<details>
<summary>复用本地课程仓库或离线构建</summary>

用 `python tools/build.py --source ../sa-lab-handout` 可以从本地 Git 仓库读取固定版本，脚本不会修改原仓库。首次离线构建还需要加 `--offline`，并提前缓存 Gradle 和所需依赖。框架已经导出后，直接运行 `python tools/build.py --offline` 即可。

</details>

## 自动推导

[Compose.java](experiments/inference/a2/Compose.java) 没有任何注解。循环每轮执行 `a++` 和 `b--`，递归函数 `twice(n)` 每层加 2，直到 `n == 0`。用下面的命令同时推导两者的性质。

```sh
python tools/compare.py --polynomial on --loops infer --infer-contracts --case experiments/inference/a2/Compose.java
```

| 表达式 | 自动证明的关系 | 推导前 → 推导后 |
| --- | --- | --- |
| `balance = a + b` | 每次到达循环头时，`a + b == 0`。 | `+-0` → `0` |
| `error = twice(n) - 2*n` | `twice` 正常返回时，结果等于 `2*n`。 | `+-0` → `0` |
| `balance + error` | 以上两项都为零。 | `+-0` → `0` |

手写组为这个例子单独提供[循环不变量](docs/examples/Compose.inv)和[函数契约](docs/examples/Compose.spec)。以下命令验证这两条等式。

```sh
python tools/compare.py --case experiments/inference/a2/Compose.java --polynomial on --loops verify --hints docs/examples/Compose.inv --contracts --spec docs/examples/Compose.spec
```

这两条命令的 **Before** 和 **After** 都开启了 E-graph 和多项式优化。**Before** 尚未使用循环不变量和函数契约，因此运行 `Compose` 时会提示 `before failed expected bounds`。**After** 在第一条命令中自动推导这些等式，在第二条命令中验证手写标注。两次运行的 **After** 列都应得到三个 `0`，并显示 `failed_after: 0`。

**循环不变量**。每个候选都使用一张独立的 E-graph。先检查到达循环头的各条入口路径，再只假设当前候选成立，检查包括 `continue` 在内的每一条回边。`break` 路径保留退出时的实际状态。

**函数摘要**。验证器用入口时的参数值检查所有正常返回路径。递归调用可以代入当前函数自身的候选。在 [MutualRec](experiments/contracts/a2/MutualRec.java) 中，验证器会展开一层辅助函数，回到当前函数的递归调用。优先尝试无条件摘要，失败后再从形参比较中提取等式前提。调用处必须先证明实参满足前提，才能使用带前提的摘要。

自动模式会忽略对应的源码注解和外部文件。搜索有预算限制，需要多个候选互相支持才能成立的关系也可能漏掉。详见[推导流程](docs/inference.md)和[回归测试](tools/test_inference.py)。

## 手写证明

### 循环不变量

在 `while` 或 `for` 前写 `//@ invariant a + b == 0`，例如 [Balance.java](experiments/loops/a1/Balance.java)。验证器会联合验证同一个循环上的所有等式。也可以用 `//@ invariant i in {0,1,2}` 这样的有限集合区分不同轮次，提高指针分析精度。

```sh
python tools/compare.py --loops verify --case experiments/loops/a1/Balance.java
```

### 手写 ghost 变量

[GhostSquares.java](experiments/ghosts/a1/GhostSquares.java) 中的 `x` 和 `y` 从零开始。辅助整数 `k` 记录循环已经执行的次数，只存在于证明中，不改变 Java 程序的运行。

```java
//@ ghost int k = 0
//@ update k = k + 1
//@ invariant x == 2 * k
//@ invariant y == k * k
while (n > 0) {
    y = y + x + 1;
    x += 2;
    n /= 2;
}
```

```sh
python tools/compare.py --polynomial on --loops verify --case experiments/ghosts/a1/GhostSquares.java
```

执行一轮后，`x' = 2*k + 2`、`y' = k*k + 2*k + 1`，两条等式对 `k' = k + 1` 仍然成立。正常退出时，分析器不需要知道 `k` 的具体值就能证明 `x*x == 4*y`，排除把结果设为 `-1` 的分支，将查询收窄为 `+`。

Ghost **仅支持手写**。每条回边上的更新同时生效，省略 `update` 可以保存入口快照。含 ghost 的注解组始终需要验证。谨慎使用 `--loops assume`，它会直接信任不含 ghost 的普通注解。详见[循环指南](docs/loops.md#ghost-变量)。

### 直接递归与互递归

[直接递归示例](experiments/contracts/a2/DoubleRec.java) 只需声明正常返回值与入口形参之间的等式。

```java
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

在基例上，验证器检查 `0 == 2 * 0`。在递归路径上，用内层调用的返回等式代入当前表达式。剩下的证明目标是 `2 * (n - 1) + 2 == 2 * n`。当调用方令 `n = args.length` 时，就能推出 `twice(n) - (n + n) == 0`。

可选的前置条件**只支持等式**，例如 `//@ requires a == b` 或 `//@ requires a + 2 == 0`。验证函数体时，这些等式是局部假设。使用契约时，必须先证明实参满足等式。[Accumulator](experiments/contracts/a2/Accumulator.java) 要求 `n + acc == 0`。递归调用传入的两个实参之和 `(n - 1) + (acc + 1)` 与 `n + acc` 属于同一个等价类，因此仍满足前置条件。写入不等式会使契约得到 `UNKNOWN`。

对于[互递归](experiments/contracts/a2/MutualRec.java)，验证器会检查整组函数之间的证明依赖。某个契约失败时，依赖它的契约也会被撤销。契约只保证**满足前置条件且正常返回时**的等式，不证明递归终止。可达性和堆副作用仍由原来的工作列表算法处理。详见[函数契约指南](docs/contracts.md)。

### 看懂验证结果

| 状态 | 含义 |
| --- | --- |
| `INFERRED` | 自动生成的候选已通过验证。 |
| `SATURATION_LIMIT` | 达到重写预算，保留已证等式。 |
| `GRAPH_LIMIT` | 图中已有 1,024 个二元节点。仍可直接化简无需新增节点的等式，如 `x-x`。 |
| `VERIFIED` | 证明通过。每个调用点仍需单独检查实参是否满足前置条件。 |
| `UNKNOWN` | 证明受阻。分析器忽略这项注解，报告第一个未解决的目标或原因。 |
| `SKIPPED` | `main` 中某次调用无法使用已验证的契约，该调用保留普通分析结果。 |

开启 `--polynomial on` 后，把 `Balance` 的不变量改为 `a - b == 0`，可以看到下面的诊断。

```text
INVARIANT 11 UNKNOWN preservation | candidate [a - b == 0] | goal b@head + 1 == b@head - 1 | reduced [0 == 2]
```

执行一次循环体后，两个计数器的差会增加 2，因此保持性验证卡在 `0 == 2`。诊断直接展示符号推理中的待证等式。验证器不搜索具体反例，也不使用 SMT 求解器。

## 整数溢出

默认按数学整数分析加、减、乘和取负。`--overflow`（或 `--overflow on`）模拟 Java 32 位 `int` 回绕。`--overflow off` 等同于不传参数。两次对照运行使用同一设置，报告中的 `metadata.overflow` 记录这个选择。直接启动 JVM 时，在 `-jar` 前加 `-Dpku.overflow=true` 即可开启。

```sh
python tools/compare.py --case build/handout/tests/a1/ReuseAfterKill.java --report results/math.json
python tools/compare.py --case build/handout/tests/a1/ReuseAfterKill.java --overflow --report results/java.json
```

查看两份报告中 `after` → `a1-ReuseAfterKill` → `rows` → `1`。默认模式下 `x*x` 得到 `+0`。开启回绕后得到 `+-0`，因为 `46341 * 46341` 会变成负数。分析真实 Java 执行结果时请开启 `--overflow`。

该选项同时作用于基线、两种 E-graph 引擎、循环不变量和函数契约。除法仍向零截断，显式窄化转换仍遵循 Java 语义。`javac` 已经折叠为字面量的表达式无法从 IR 还原。若两个模式的答案不同，可在 `Example.out` 旁提供 `Example.overflow.out`，回绕模式会优先使用它。

## 选择等式推理方式

| 选项 | 推理方式 |
| --- | --- |
| `--polynomial off`（默认） | 纯 E-graph，用显式规则探索结合律、分配律、提取公因式和负号变换。 |
| `--polynomial on` | 使用多项式索引合并同类项、联合化简多个等式。例如在 Java `int` 语义下，可以约去 [`3*x == 3*y`](experiments/loops/a1/OddFactor.java) 中的奇数因子。 |
| `--polynomial compare` | 用相同的分析设置运行两次。**Before** 是纯 E-graph，**After** 开启多项式优化。 |

两种模式都保留操作数排序、同余闭包、常量折叠和带前提的除法规则。纯模式每次饱和默认最多 8 轮，每张图最多生成 384 个节点、尝试 100000 次匹配。分别用 `--saturation-rounds`、`--saturation-nodes`（0–512）和 `--saturation-matches` 调整。达到预算后仍会保留已证明的等式。[查看实现细节](docs/architecture.md)

## 实验结果

### 符号查询达到参考下界的比例

[文字报告](report.pdf)和[幻灯片](slides.pdf)选取了 43 个含符号查询的公开程序和 26 个自建程序。每个 `testSign` 编号在所属程序中只计一次，排除指针查询。若参考答案是 `L .. U`，课程评分允许结果落在两者之间，表中只把结果恰好等于 `L` 的查询计为最优。

| 分析配置 | 原始测试（默认） | 自建测试（默认） | 原始测试（Java `int`） | 自建测试（Java `int`） |
| --- | ---: | ---: | ---: | ---: |
| 原分析器 | 118/122 | 11/67 | 117/122 | 10/67 |
| 纯 E-graph | 122/122 | 35/67 | 121/122 | 34/67 |
| 加入多项式优化 | 122/122 | 42/67 | 121/122 | 42/67 |
| 多项式 + 自动推导不变量和函数契约 | 122/122 | 63/67 | 121/122 | 63/67 |
| 多项式 + 验证手写标注 | 122/122 | 64/67 | 121/122 | 64/67 |

默认采用数学整数语义。开启 `--overflow` 后，`ReuseAfterKill` 第 1 条查询需要考虑平方溢出得到负数的情况，`AlgebraGuards` 第 5 条查询的参考答案也随之改变。可以查看[逐条查询结果](docs/experimental-results.csv)和[各类测试的统计](docs/technical-report.md#4-evaluation)。

在自建测试上，自动推导使达到下界的查询从 42 个增加到 63 个。例如在 [Compose](#自动推导) 中，分析器同时证明了 `a + b == 0` 和 `twice(n) == 2*n`，三个查询的结果都收窄为 `0`。手写组多解决的一个查询来自 [GhostSquares](#手写-ghost-变量)，其中用辅助变量记录了循环轮数。

### 包含指针查询的精度对比

下表沿用 Java `int` 回绕语义。复现这些数字时需要开启 `--overflow`。

对照脚本把每个程序编译一次，用两个 JVM 分别分析。若新的符号集合或分配点集合是原答案的**真子集**，就记为更精确。结果变宽或两个集合不可比较都记为退化。课程评分允许答案落在一定范围内，因此两边即使都是满分，精度也可能不同。

| 测试集 | 对照方式 | 查询数 | 更精确 | 退化 |
| --- | --- | ---: | ---: | ---: |
| 公开 A1–A5 | 基线 → E-graph 加多项式优化 | 258 | 4 | 0 |
| 公开 A1–A5 | 纯 E-graph → 增加自动推导 | 258 | 1 | 0 |
| 公开 A1–A5 | 基线 → 纯 E-graph 加自动推导 | 258 | **5** | 0 |
| 15 个循环和函数样例 | 纯 E-graph → 增加自动推导 | 19 | **16** | 0 |
| 8 个表达式、调用及堆样例 | 基线 → E-graph 加多项式优化 | 42 | 31 | 0 |

公开程序的两次课程评分均为 150/150。基线关闭 E-graph，仍包含整数区间、单点常量运算和小循环分区。这些能力也会提高基线的精度，因此这里重新逐条比较了两侧的答案。以 `LoopAllocation` 为例，自动推导得到 `i in {0,1,2}` 后，查询 2 从 `{1,2}` 收窄为 `{2}`。各专项测试集存在重叠，结果应分开看。[对照实验详情](docs/evaluation.md) · [自动推导结果](docs/inference.md#实测结果)

下面前两条命令分别将基线答案保存在 `public.json` 的 `before` 中，将最终答案保存在 `auto-public.json` 的 `after` 中。第三条运行 15 个专项程序。最后一条用同一组循环注解单独比较多项式优化的效果。

```sh
python tools/compare.py --overflow --polynomial on --report results/public.json
python tools/compare.py --overflow --loops infer --infer-contracts --report results/auto-public.json
python tools/compare.py --overflow --loops infer --infer-contracts --extra --report results/auto-extra.json
python tools/compare.py --overflow --polynomial on --extra --report results/extra.json
python tools/compare.py --overflow --polynomial compare --loops verify --extra --report results/poly-loops.json
```

用下面的命令检查循环、函数契约、自动推导、ghost 变量、Java 语义和评测脚本。

```sh
python tools/test_loops.py
python tools/test_contracts.py
python tools/test_inference.py
python tools/test_ghosts.py
python tools/test_semantics.py
python tools/test_tools.py
```

内存有限时可用 `--jobs 1` 串行运行。JSON 报告包含构建哈希、饱和预算、每个程序的两侧答案及 `failed_before` 和 `failed_after`。只有符合标准答案上下界的收窄才计入提升。出现退化或启用扩展后的答案越界时，脚本返回非零退出码。

为防止两侧误用相同配置，比较脚本会检查 `_JAVA_OPTIONS`、`JAVA_TOOL_OPTIONS` 和 `JDK_JAVA_OPTIONS`。若其中直接设置了 `-Dpku.*`，请移除对应选项，改用脚本参数。内存和编码设置可以保留。

## 添加自己的测试

1. 复制一份[示例程序](experiments)和同名 `.out` 文件。按课程类型放在名为 `a1` 到 `a5` 的目录中，确保公开类名与文件名一致。
2. 给每个 `Benchmark.testSign` 或 `Benchmark.test` 查询分配唯一编号。在 `.out` 中逐行写入预期答案或允许的范围，例如 `1: 0`。
3. 运行 `python tools/compare.py --case path/to/a2/Example.java`，按需添加验证参数。使用外部注解时，可在 `--case` 后加 `--loops verify --hints file.inv` 或 `--contracts --spec file.spec`。公开实验通过[独立注解文件](experiments/hints)保持原测试不变。

## 代码阅读路线

| 文件 | 主要职责 |
| --- | --- |
| [MySolver.java](src/main/java/pku/MySolver.java) | 从 `CombinedAnalysis.solve` 读到 `step_joint` 和 `propagate`。工作列表记录最近三个调用点，合流整数符号、对象引用和堆状态。 |
| [IntEGraph.java](src/main/java/pku/IntEGraph.java) | 复用表达式节点、合并等价类、重建父节点，并用显式重写或多项式规范化判断等价。 |
| [LoopHint.java](src/main/java/pku/LoopHint.java) · [InvariantVerifier.java](src/main/java/pku/InvariantVerifier.java) | 定位循环头，验证初始条件和保持性，提供出口等式或按计数器取值区分状态。 |
| [FunctionContract.java](src/main/java/pku/FunctionContract.java) · [ContractVerifier.java](src/main/java/pku/ContractVerifier.java) | 保存形参入口值，检查每个正常返回点，维护契约之间的证明依赖。 |
| [LoopInference.java](src/main/java/pku/LoopInference.java) | 从循环体和出口表达式生成候选，逐条验证。 |
| [ContractInference.java](src/main/java/pku/ContractInference.java) | 推导正常返回值与入口参数的关系，在调用处检查等式前提。 |
| [CandidateTerms.java](src/main/java/pku/CandidateTerms.java) | 从直线 IR 还原算术表达式，为循环和函数提供候选。 |
| [GhostVariables.java](src/main/java/pku/GhostVariables.java) | 解析辅助变量，在入口初始化，在回边并行更新并隐藏出口绑定。 |
| [Expr.java](src/main/java/pku/Expr.java) | 解析循环不变量与函数契约共用的整数表达式。 |
| [compare.py](tools/compare.py) | 准备输入、执行两次分析、评分和保存报告。 |

## 适用范围与来源

分析器面向 Lab A 的 Java 子集。循环验证支持 `main` 中可唯一定位的简单循环。契约支持方法名唯一、参数均为 `int` 的 `static int` 方法，每个方法可声明一条返回等式。遇到不支持的控制流或超过证明预算时，验证器可能返回 `UNKNOWN`。开启 `--overflow` 后，单点运算模拟 Java `int` 回绕，可能溢出的区间先保留所有符号，再尝试用等式收窄。详见[分析架构与限制](docs/architecture.md)。

设计参考了 Willsey 等人的 [*egg: Fast and Extensible Equality Saturation*](https://doi.org/10.1145/3434304) 和 [egg 源码](https://github.com/egraphs-good/egg)。等式引擎使用 Java 实现。仓库包含 Lab A 求解器、扩展和专项示例，课程框架与评分器由构建脚本单独获取。详见[上游项目和归属说明](docs/upstream.md)。
