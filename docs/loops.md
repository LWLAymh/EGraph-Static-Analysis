# Loop invariants

[English overview](../README.md) · [中文主页](../README_zh.md) · [Loop examples](../experiments/loops/a1) · [Public annotations](../experiments/hints)

## 从平衡计数器开始

[Balance.java](../experiments/loops/a1/Balance.java) 用两个方向相反的计数器说明合流时会丢失什么。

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

循环头在条件检查前。无论是否执行过循环体，两个计数器的和都为零。原分析把各自的符号分别合流，得到的 `c` 是 `+-0`。在正常出口，带不变量的分析把 `b` 表示为新的符号 `t`，把 `a` 表示为 `0 - t`，所以 E-graph 能把 `c` 化简成 `0`。

[Offsets.java](../experiments/loops/a1/Offsets.java) 展示了用两条等式表达相同结论的方法。由于 `i` 从 1 开始，循环头上应写 `a == i - 1` 和 `b == 1 - i`。每条等式单独占一行，验证器把它们当成一个合取式。

## 运行

在仓库根目录执行。已经构建过旧版本的用户也需要重新构建。

```sh
python tools/build.py
python tools/compare.py --loops verify --case experiments/loops/a1/Balance.java
python tools/compare.py --loops verify --extra --report results/loops-verify.json
python tools/compare.py --loops verify --report results/loops-verify-public.json
python tools/test_loops.py
```

每次循环对照都使用同一份字节码，前后两次均开启 E-graph，只有后一次读取注解。省略 `--loops` 时仍按原来的方式比较 E-graph 本身。加上 `--loops` 后，`--extra` 对应专门的循环样例集。

| 模式 | 行为 |
| --- | --- |
| `--loops assume` | Phase 1。信任能解析和定位的注解，标记为 `ASSUMED`。错误等式可能导致错误结论，仅用于实验。 |
| `--loops verify` | Phase 2。仅采用 `VERIFIED` 的注解组。未能证明时报告 `UNKNOWN`，忽略该组注解，沿用原分析。 |

### 编写注解

- 在 `main` 的 `while` 或 `for` 前写一行或多行 `//@ invariant`。使用独立的整数局部变量和简单条件，如 `i < n`。建议先把 `args.length` 读入 `n`。
- 等式支持整数、变量、括号、一元负号、加减和乘法。左边需能通过加减移项解出一个首变量，例如 `a+b == 0`、`x == 2*i` 或 `square == i*i`。同一组的首变量必须互异，替换依赖不能成环。
- 有限集合使用 `i in {0,1,2}`，最多 16 个不同的值。集合必须覆盖最后一次条件检查时的计数器值。当前同一循环只支持一个有限集合或一组等式。
- 也可以传入单独的 `.inv` 文件，用原 Java 源文件中从 1 开始的循环行号标定位置。公开测试使用 [experiments/hints](../experiments/hints) 下的文件，课程测试及答案保持原样。

例如 [LoopAllocation.inv](../experiments/hints/a3/LoopAllocation.inv) 包含 `22: i in {0,1,2}`。可显式指定注解文件。

```sh
python tools/compare.py --loops verify --case build/handout/tests/a3/LoopAllocation.java --hints experiments/hints/a3/LoopAllocation.inv
```

单独运行 Tai-e 时需在 `-jar` 前传入 `-Dpku.loops=verify` 和 `-Dpku.hints=path/to/case.inv`。源码注释由 Python 启动器提取，class 文件本身没有这些注释。自建测试遵循课程目录与命名约定，放在 `a1` 等目录，并提供同名的 `.out` 文件。

## 如何验证

1. [LoopHint](../src/main/java/pku/LoopHint.java) 利用调试行号和指向条件判断的回边匹配循环。表达式按变量名解析到 IR 中唯一的整数局部变量。
2. [InvariantVerifier](../src/main/java/pku/InvariantVerifier.java) 先从程序入口符号执行到循环头，检查初始状态。这里不允许假设候选等式。
3. 对归纳步骤在单独的 E-graph 中创建任意满足全部候选式的符号状态。检查循环体的每条回边，包括 `continue`。无法决定的分支同时探索两边。有限集合逐个检查每个可能的头部值。退出边不要求重新建立不变量。
4. 例如 `a+b == 0` 的初值是 `0+0`，保持性化简为 `(0-t+1)+(t-1) == 0`。多项式系数遵循 Java 的 32 位整数回绕。验证不依赖 SMT。
5. 验证只使用静态推理，不枚举程序输入。初始条件未通过时报告 `UNKNOWN initiation`，归纳保持性未通过时报告 `UNKNOWN preservation`。例如将 Balance 的注解改成 `a-b == 0`，在假设 `a=b=t` 下，下一轮的差化简为 `(t+1)-(t-1)=2`。因此验证器不会采用这条注解，也不推断具体输入能否到达这条路径。

## 如何定位卡住的等式

`--loops verify` 在第一条无法完成的证明义务处停止。终端和 JSON 的 `after[程序名].invariants` 会同时显示诊断。可以单独建立 `blocked.inv`，写入 `11: a - b == 0`，再对 [Balance](../experiments/loops/a1/Balance.java) 运行以下命令。

```sh
python tools/compare.py --loops verify --case experiments/loops/a1/Balance.java --hints blocked.inv --report results/blocked.json
```

```text
INVARIANT 11 UNKNOWN preservation | candidate [a - b == 0] | goal b@head + 1 == b@head - 1 | reduced [0 == 2]
```

- `candidate` 指向原注解。同一行有多个候选式时，只显示阻塞验证的那一条。
- `goal` 是移项、代入当前状态后的待证关系。`b@head` 表示该轮开始时的自由符号，`x@IR12` 表示第 12 号 IR 指令产生的未建模值，`e#N` 是没有变量名的原子。
- `reduced` 将两边的差按 Java `int` 运算化简为 `0 == 左侧 - 右侧`。两边已是常量时直接看 `goal`。有限集合会显示待证的成员关系，如 `3 in [1, 2]`。

`0 == 2` 在当前符号路径上不可能成立。优先检查候选式和这条路径是否可达。保留符号时，例如 `a == b*b` 得到 `0 == 2*b@head`，应检查是否缺少条件或其他不变量、某条 IR 是否未建模、规则或展开预算是否不足，也可能是候选式本身有误。诊断不会假设这条路径实际可达，也不会枚举输入。

这个故意写错的注解会被忽略，程序退回未使用提示的 E-graph 分析。在 Balance 的严格预期下会出现 `Failed expected bounds`，诊断仍保存在报告中。解析错误、循环定位失败和证明预算耗尽等情况会直接报告原因。

## 如何使用

[MySolver](../src/main/java/pku/MySolver.java) 的 `bindExit` 只在循环条件判假、从正常出口离开时替换表达式。每个循环都有自己的自由符号，首轮零次迭代和后续出口使用同一组绑定。循环内直接 `break` 可以跳过保持性更新，因此不接收这组绑定。条件等式不会加入全局并查集。

有限集合采用另一种机制。`partition` 按已知循环计数器值区分工作列表上下文、调用和分配点。离开循环时重新合流。值未知或不属于给定集合时退回普通合流，不静默删除可行路径。由此可以在同一个分配点区分不同迭代产生的对象。

## 本地结果

Windows、JDK 17，课程框架版本见[上游说明](upstream.md)。下表基线是开启 E-graph、未加循环提示的版本。

| 测试 | 程序 | 查询 | 更精确 | 不变 | 退化 |
| --- | ---: | ---: | ---: | ---: | ---: |
| A1–A5 公开数据 | 75 | 258 | 2 | 256 | 0 |
| 循环专项 | 6 | 8 | 7 | 1 | 0 |

公开数据中有 6 个程序带独立注解，全部通过验证。A3 的 `LoopAllocation` 查询 2 和 3 从 `{1,2}` 缩到 `{2}`，两个模式得分都为 150/150。收益来自按计数器区分迭代。其余已标注公开程序的查询没有变化。遍历公开答案下界后，仍有 3 个查询未达到下界，分别是 `ReuseAfterKill#1`、`AliasOverlap#6` 和 `FieldCarry#7`。这三处不涉及循环。

| 专项程序 | 变化 |
| --- | --- |
| [Balance](../experiments/loops/a1/Balance.java) | `a+b` 和 `c+1` 分别从 `+-0` 变为 `0` 和 `+` |
| [Offsets](../experiments/loops/a1/Offsets.java) | 两条计数器等式共同推出 `a+b == 0` |
| [Squares](../experiments/loops/a1/Squares.java) | 验证奇数和等于平方，`square-i*i` 得到 `0` |
| [ContinueBalance](../experiments/loops/a1/ContinueBalance.java) | 两条回边上都保持等式，输出 `0` 和 `+` |
| [BalanceBranch](../experiments/loops/a1/BalanceBranch.java) | 排除循环后不可达的赋值，答案变为 `+` |
| [BreakBalance](../experiments/loops/a1/BreakBalance.java) | 正常退出得到 0，提前退出可能得到 1。合流后仍为 `+-0`，保留了两种可能性 |

## 当前边界

验证器面向课程子集，只处理入口方法中可唯一定位的简单循环头。复杂条件、异常处理、嵌套循环、依赖前一循环的证明、同名变量和分支条件推理均有限制。每组证明最多访问 4096 条 IR 指令，超限返回 `UNKNOWN`。不能建模的整数赋值使用新的未知值。没有进行自动不变量发现，也没有证明整个分析器对任意 Java 程序都可靠。
