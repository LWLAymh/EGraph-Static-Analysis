# 让 E-graph 自动发现循环不变量和函数摘要

[中文首页](../README_zh.md) · [循环验证](loops.md) · [函数契约](contracts.md) · [回归测试](../tools/test_inference.py)

自动模式在 Tai-e IR 上提出候选，再逐条证明。循环候选之间不共享假设。一个函数只有在证明通过后，才可以供另一个函数使用。默认启用纯 E-graph，也可以沿用多项式优化。两种模式都不需要 SMT 或具体执行样本。

## 运行

在仓库根目录运行。代码更新后需要重新构建一次 JAR。

```sh
python tools/build.py --offline
python tools/compare.py --loops infer --case experiments/loops/a1/Balance.java
python tools/compare.py --infer-contracts --case experiments/contracts/a2/MutualRec.java
python tools/compare.py --loops infer --infer-contracts --extra --jobs 4 --report results/auto-extra.json
python tools/compare.py --loops infer --infer-contracts --jobs 4 --report results/auto-public.json
python tools/test_inference.py
```

首次构建需要先按照[快速上手](../README_zh.md#快速上手)准备好课程框架。单独传 `--loops infer` 时，`--extra` 选择循环样例。单独传 `--infer-contracts` 时，`--extra` 选择函数样例。两个选项一起用会运行这两组程序。去掉 `--extra` 会运行公开测试。直接启动 JVM 时，对应的参数是 `-Dpku.loops=infer` 和 `-Dpku.inferContracts=true`。

`Before` 和 `After` 都启用 E-graph。前者不推导，后者启用指定的推导。加 `--polynomial on` 会在两边都开多项式优化。只有 `--polynomial compare` 会改变对照方式，两边都推导，分别使用纯 E-graph 和多项式优化。自动推导对应的注解和外部文件不会传给分析器。评分脚本读取 `.out` 检查答案，Java 的候选生成器不接触它。

## 一次运行看两种推导如何配合

[Compose.java](../experiments/inference/a2/Compose.java) 完全没有注解。循环每轮执行 `a++`、`b--`。递归函数 `twice` 在基例返回 0，每一层加 2。可以直接观察两项结果和它们的和。

```sh
python tools/compare.py --loops infer --infer-contracts --case experiments/inference/a2/Compose.java
```

| 查询 | 表达式 | 关闭自动推导 | 开启自动推导 | 关键证据 |
| --- | --- | --- | --- | --- |
| 1 | `a+b` | `+-0` | `0` | 循环不变量 `a+b == 0` |
| 2 | `twice(n)-2*n` | `+-0` | `0` | 递归摘要 `result == 2*n` |
| 3 | 两者之和 | `+-0` | `0` | 将两个独立的证明结果代入后续表达式 |

## 循环从哪里开始读

1. [LoopHint.load](../src/main/java/pku/LoopHint.java) 看到 `infer` 后调用 [LoopInference.infer](../src/main/java/pku/LoopInference.java)。从向前跳回的 IR 边寻找循环头，检查循环入口和正常出口的形状。
2. `discover` 找循环前赋过值、循环中又被修改的整数。入口扫描得到的常数只用来猜等式。例如遇到 `a=0, b=0, i=1`，就可以提出 `a+b == 0` 和 `a-i == -1`。初始扫描可能只看到了某一条路径上的值，所有候选仍要检查正式的入口条件。
3. `exitCandidates` 通过 [CandidateTerms](../src/main/java/pku/CandidateTerms.java) 还原正常出口后最多 48 条直线 IR。假设看到 `t1=x*x`、`t2=4*y`、`t3=t1-t2`，就提出 `x*x == 4*y`。这一步只是提出问题。即使程序最后计算这个差，也不能据此假设它为零。
4. `templates` 还会尝试单个变量的初值、和、差、缩放、平方、乘积等关系。模板最多选 8 个变量。每个循环最多保存 64 个等式候选，证出 6 个就停止。对于常数边界，还可以单独检查不超过 16 个值的计数器集合。
5. `prove` 每次新建只含当前候选的 `LoopHint` 和 [InvariantVerifier](../src/main/java/pku/InvariantVerifier.java)。先从程序入口开始，在第一次到达循环头的各条路径上证明它。然后给循环头的局部变量新建符号，仅假设当前候选，执行一次循环体。所有可能的回边都要重新满足同一关系，包括 `continue`。无法判断的分支保留两边。不能证明就丢弃当前候选，不用它证明下一条。
6. `prepareExit` 把通过的等式放到新的出口符号上。[MySolver.bindExit](../src/main/java/pku/MySolver.java) 只在循环条件判断产生的正常出口使用它们。中途 `break` 可能发生在更新了部分变量之后，要按退出时的真实状态合流。

以 [Balance](../experiments/loops/a1/Balance.java) 为例，初值满足 `0+0 == 0`。归纳步只假设 `A+B == 0`，验证 `(A+1)+(B-1) == 0`。验证成功，出口就能得到 `a+b` 为零，`a+b+1` 为正。即便去掉注解，也可以获得同样的结论。

独立证明有明确的局限。例如 `a`、`b` 初始都为 0，循环体只交换它们。单独假设 `a==0` 时，下一轮的 `a` 等于旧的 `b`，所以不能推断 `a==0`。此时依然可以单独证明 `a==b`。若希望互相借用假设，可以手写多条注解，用 `--loops verify` 验证它们的合取。

## 函数摘要如何证明

[ContractInference](../src/main/java/pku/ContractInference.java) 优先访问被调用方法。自动模式最多尝试 64 个仅接受 `int` 参数、返回 `int` 的静态方法。常规模板取前 4 个形参、IR 常数和算术组合。直线函数也会从返回语句还原表达式，例如 `x += 7; return x*y;` 会提出 `result == (x+7)*y`，其中 `x` 和 `y` 都指入口值。

- 自动推导先检查静态调用之间是否存在正常返回路径。起初把参与检查的方法都视为不能返回。找到能走到 `return` 的路径后，调用者就可以沿该调用继续前进，反复检查直到集合稳定。这样即使 `f` 和 `g` 互相调用且忽略返回值，也不会把无基例的递归环当作已证明的常量摘要。这一步只检查控制流，手写契约仍按部分正确性验证。
- 先尝试无前提摘要。找不到时，从相等或不等分支提取最多两组形参相等关系作为备选前提。每种前提最多验证 32 个返回表达式，首个通过的摘要会被保留。
- 每次检验都新建 [ContractVerifier](../src/main/java/pku/ContractVerifier.java) 和证明图，保留形参入口快照。每条可能的正常返回路径都要满足等式。路径探索最多处理 512 个 IR 步骤，遇到异常处理、无法验证的跳转或预算耗尽会放弃该候选。
- 递归调用处可以代入当前函数自身的候选。以 [DoubleRec](../experiments/contracts/a2/DoubleRec.java) 为例，先检验 `n==0` 时的返回值，再检验 `2*(n-1)+2 == 2*n`。自动模式还要求至少发现一条不借用自身递归假设的正常返回路径。
- 对 [MutualRec](../experiments/contracts/a2/MutualRec.java)，验证 `g` 时可以展开一层尚无摘要的 `f`，在 `g → f → g` 回到自身时只使用 `g` 自己的假设。证明通过后，另外验证 `f` 时就能复用已证的 `g`。这只证明正常返回时的结果，不证明程序一定终止。
- [Guarded](../experiments/contracts/a2/Guarded.java) 只能得到 `requires x == y => result == 2*x`。每次调用都要重新检查前提，`twice(-1, 0)` 会打印 `SKIPPED` 并保留普通分析的结果。摘要只精化返回值，已有的堆效果和正常返回可达性仍由主分析处理。

`INFERRED` 表示通过证明，`UNKNOWN` 表示当前搜索或验证能力不足。出现 `GRAPH_LIMIT` 表示二元节点达到硬上限，直接化简仍可继续。出现 `SATURATION_LIMIT` 说明某张图达到了饱和预算，其他独立候选仍可继续。带有多层嵌套、复杂控制流、超出模板范围的关系可能需要手写注解或更强的重写规则。

## 实测结果

以下每一行都用相同的等式引擎对比开关自动推导前后的结果。扩展集只统计 `experiments/loops` 和 `experiments/contracts`，没有把单独的演示程序算进去。

| 测试集 | 程序 | 查询 | 变精确 | 退化 | 推导的循环关系 | 推导的摘要 | 评分变化 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 公开 A1–A5，纯 E-graph | 75 | 258 | 1 | 0 | 9 | 20 | 150 → 150 |
| 扩展集，纯 E-graph | 15 | 19 | 16 | 0 | 14 | 5 | 17 → 30 |

- 在 `a3/LoopAllocation` 中，推导出 `i in {0,1,2}` 后，主分析能分开两轮写入。查询 2 从 `1 2` 缩小到 `2`。普通的小循环分区只区分程序状态，已验证的有限计数器还会区分堆对象。
- 扩展集有 13 个程序在关闭推导时未满足答案要求，开启后全部达到要求。9 个程序的部分等式搜索触及了饱和预算，之前已经证明的等式仍可使用。
- 公开集有 3 条循环诊断和 7 条函数诊断为 `UNKNOWN`。查询得分满分仍可能有无法证明的候选式。
