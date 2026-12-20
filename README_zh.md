# EGraph Static Analysis

[English](README.md) · [快速上手](#快速上手) · [自动推导](#自动推导) · [手写 ghost](#手写-ghost-变量) · [实验结果](#实验结果) · [分析架构](docs/architecture.md)

本项目在 [sa-lab-handout](https://github.com/Flying2019/sa-lab-handout) 的 Lab A 基础上，用 **E-graph（等价图）** 提高符号分析和指针分析的精度。分析器用 Java 17 编写，处理 [Tai-e](https://github.com/pascal-lab/Tai-e) 生成的中间表示。

假设完全不知道 `a` 是正数、负数还是零，能确定 `(a + 7) - (7 + a)` 的结果吗？单看两边的符号很难判断。E-graph 利用交换律把两个和放进同一个等价类，因此能证明它们的差**一定为零**。

分析器在赋值、函数调用和堆读取之间跟踪等式，支持**自动推导循环不变量和递归函数摘要**，也能用同一套等式引擎验证手写注解。证明过程不依赖 SMT 求解器。

在 [A1–A5 的 75 个公开程序](#实验结果)上，相比本项目的基线，扩展版让 **258 个查询中的 22 个更精确**。两者的课程得分都是 150/150。

## 快速上手

准备 Git、Python 3.10+ 和 JDK 17，确认终端能够运行 `java` 和 `javac`。如果本机的 Python 命令叫 `python3`，请替换下面的 `python`。

```sh
git clone https://github.com/LWLAymh/EGraph-Static-Analysis.git
cd EGraph-Static-Analysis
python tools/build.py
python tools/compare.py --case experiments/a1/Identities.java
```

[构建脚本](tools/build.py) 将[固定版本的课程框架](docs/upstream.md) 导出到 `build/handout/`，使用框架自带的 Gradle Wrapper 构建分析器。首次构建需要访问 GitHub 和 Gradle 依赖源。请修改 `src/` 中的 Java 文件，修改后重新构建。`build/` 中的文件由脚本生成。

[Identities.java](experiments/a1/Identities.java) 先执行 `a = args.length - 4`、`b = a + 7` 和 `c = 7 + a`。运行后，7 个查询的答案都会更精确。前三个查询可以这样理解。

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
python tools/compare.py --loops infer --infer-contracts --case experiments/inference/a2/Compose.java
```

| 表达式 | 自动证明的关系 | 推导前 → 推导后 |
| --- | --- | --- |
| `balance = a + b` | 每次到达循环头时，`a + b == 0`。 | `+-0` → `0` |
| `error = twice(n) - 2*n` | `twice` 正常返回时，结果等于 `2*n`。 | `+-0` → `0` |
| `balance + error` | 以上两项都为零。 | `+-0` → `0` |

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
python tools/compare.py --loops verify --case experiments/ghosts/a1/GhostSquares.java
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
| `VERIFIED` | 证明通过。每个调用点仍需单独检查实参是否满足前置条件。 |
| `UNKNOWN` | 证明受阻。分析器忽略这项注解，报告第一个未解决的目标或原因。 |
| `SKIPPED` | `main` 中某次调用无法使用已验证的契约，该调用保留普通分析结果。 |

开启 `--polynomial on` 后，把 `Balance` 的不变量改为 `a - b == 0`，可以看到下面的诊断。

```text
INVARIANT 11 UNKNOWN preservation | candidate [a - b == 0] | goal b@head + 1 == b@head - 1 | reduced [0 == 2]
```

执行一次循环体后，两个计数器的差会增加 2，因此保持性验证卡在 `0 == 2`。诊断直接展示符号推理中的待证等式。验证器不搜索具体反例，也不使用 SMT 求解器。

## 选择等式推理方式

| 选项 | 推理方式 |
| --- | --- |
| `--polynomial off`（默认） | 纯 E-graph，用显式规则探索结合律、分配律、提取公因式和负号变换。 |
| `--polynomial on` | 使用多项式索引合并同类项、联合化简多个等式。例如在 Java `int` 语义下，可以约去 [`3*x == 3*y`](experiments/loops/a1/OddFactor.java) 中的奇数因子。 |
| `--polynomial compare` | 用相同的分析设置运行两次。**Before** 是纯 E-graph，**After** 开启多项式优化。 |

两种模式都保留操作数排序、同余闭包、常量折叠和带前提的除法规则。纯模式每次饱和默认最多 8 轮，每张图最多生成 384 个节点、尝试 100000 次匹配。分别用 `--saturation-rounds`、`--saturation-nodes`（0–512）和 `--saturation-matches` 调整。达到预算后仍会保留已证明的等式。[查看实现细节](docs/architecture.md)

## 实验结果

对照脚本把每个程序编译一次，用两个 JVM 分别分析。若新的符号集合或分配点集合是原答案的**真子集**，就记为更精确。结果变宽或两个集合不可比较都记为退化。课程评分允许答案落在一定范围内，因此两边即使都是满分，精度也可能不同。

| 测试集 | 对照方式 | 查询数 | 更精确 | 退化 |
| --- | --- | ---: | ---: | ---: |
| 公开 A1–A5 | 基线 → E-graph 加多项式优化 | 258 | 20 | 0 |
| 公开 A1–A5 | 纯 E-graph → 增加自动推导 | 258 | 2 | 0 |
| 公开 A1–A5 | 基线 → 纯 E-graph 加自动推导 | 258 | **22** | 0 |
| 15 个循环和函数样例 | 纯 E-graph → 增加自动推导 | 19 | **16** | 0 |
| 23 个专项样例 | 保持验证设置相同，纯模式 → 多项式优化 | 61 | 10 | 0 |

基线是本项目关闭 E-graph 的联合分析器。22 个查询的提升来自基线和最终答案的逐条比较。以 `LoopAllocation` 为例，自动推导得到 `i in {0,1,2}` 后，查询 2 和 3 都从 `{1,2}` 收窄为 `{2}`。各专项测试集存在重叠，结果应分开看。[对照实验详情](docs/evaluation.md) · [自动推导结果](docs/inference.md#实测结果)

下面前两条命令分别将基线答案保存在 `public.json` 的 `before` 中，将最终答案保存在 `auto-public.json` 的 `after` 中。第三条运行 15 个专项程序。最后一条用同一组循环注解单独比较多项式优化的效果。

```sh
python tools/compare.py --polynomial on --report results/public.json
python tools/compare.py --loops infer --infer-contracts --report results/auto-public.json
python tools/compare.py --loops infer --infer-contracts --extra --report results/auto-extra.json
python tools/compare.py --polynomial compare --loops verify --extra --report results/poly-loops.json
```

用下面的命令检查循环、函数契约、自动推导和 ghost 变量。

```sh
python tools/test_loops.py
python tools/test_contracts.py
python tools/test_inference.py
python tools/test_ghosts.py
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

分析器面向 Lab A 的 Java 子集。循环验证支持 `main` 中可唯一定位的简单循环。契约支持方法名唯一、参数均为 `int` 的 `static int` 方法，每个方法可声明一条返回等式。遇到不支持的控制流或超过证明预算时，验证器可能返回 `UNKNOWN`。多项式系数遵循 Java `int` 回绕语义，底层符号分析对未知操作数溢出的处理仍有限制。详见[分析架构与限制](docs/architecture.md)。

设计参考了 Willsey 等人的 [*egg: Fast and Extensible Equality Saturation*](https://doi.org/10.1145/3434304) 和 [egg 源码](https://github.com/egraphs-good/egg)。等式引擎使用 Java 实现。仓库包含 Lab A 求解器、扩展和专项示例，课程框架与评分器由构建脚本单独获取。详见[上游项目和归属说明](docs/upstream.md)。
