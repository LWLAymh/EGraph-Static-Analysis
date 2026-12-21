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

## Ghost 变量

Ghost 是只在某个循环的证明中使用的辅助整数。它可以记录执行历史，也可以保存初始快照。不会改写 Java 程序，不占用真实局部变量的编号。只能手写，`--loops infer` 和 `--infer-contracts` 都不会生成 ghost。

以 [GhostSquares.java](../experiments/ghosts/a1/GhostSquares.java) 为例，`x`、`y` 初始为 0。程序每次把 `n` 除以 2，没有保存已经迭代多少次。用 ghost 变量 `k` 记录这个数。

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

初始检查用 `k=0`，两条等式都成立。归纳步用满足这两条等式的任意 `k`，不再假设 `k=0`。执行循环体后，`x'=2*k+2`、`y'=k*k+2*k+1`。同时执行一次 ghost 更新得到 `k'=k+1`。验证器要证明 `x'=2*k'` 和 `y'=k'*k'`。正常退出时，即使不知道具体的 `k`，也能证明 `x*x == 4*y`，排除会把 `answer` 设成负数的分支。

本例在纯 E-graph 和多项式模式下都得到 `VERIFIED`，查询从 `+-0` 收窄为 `+`。仅用自动推导时，当前模板没能证明这条关系，结果保留为 `+-0`，未达到该样例要求的精度。也可以直接手写 `x*x == 4*y`，引入 `k` 的好处是把两个变量的变化分别写出来。

### 写法与作用域

- 把 `//@ ghost int k = 0`、`//@ update k = k + 1` 和至少一条等式不变量一起放在 `main` 中的 `while` 或 `for` 前面。`int` 和行尾分号可省略。名称不能重复，也不能与该方法的 IR 变量同名。
- 初值可使用整数常量和进入循环前已定义的真实整数变量。初值之间不相互引用。省略更新时保留快照，例如 `//@ ghost int start = x`。归纳步只能使用已声明的不变量，若需要记录快照和其他变量的关系，仍需把关系写成等式。
- 每次回到循环头时执行一次并行更新。右侧读取本轮结束时的真实变量和更新前的全部 ghost。写 `update p = q`、`update q = p` 可以交换两者。每个 ghost 最多一条更新。`continue` 走回边时会更新，`for` 的递增语句已经执行。`break` 和直接返回不走回边，不会执行更新或套用正常出口的等式。
- 初值、更新和等式共享整数表达式语法，支持加、减、乘、负号和括号，默认使用数学整数，启用 `--overflow` 后按 Java `int` 回绕。ghost 仅用于等式组，不能混入有限集合分区或函数契约。
- 推荐 `--loops verify`。即使传入 `--loops assume`，含 ghost 的组也要通过验证。未声明的更新目标、名称冲突、证明失败都会使整组被忽略，保留普通分析结果。

也可把同一组注解写到 [GhostSquares.inv](../experiments/ghosts/a1/GhostSquares.inv)。每行开头的 `14` 是循环所在行号，等式直接写在行号后。

```text
14: ghost int k = 0
14: update k = k + 1
14: x == 2 * k
14: y == k * k
```

```sh
python tools/compare.py --loops verify --case experiments/ghosts/a1/GhostSquares.java --hints experiments/ghosts/a1/GhostSquares.inv
python tools/compare.py --loops verify --case experiments/ghosts/a1/GhostSteps.java
python tools/test_ghosts.py
```

[GhostVariables.java](../src/main/java/pku/GhostVariables.java) 负责解析、初始化、并行更新和隐藏 ghost。[InvariantVerifier.java](../src/main/java/pku/InvariantVerifier.java) 在检查入口或回边的证明义务前调用 `atHeader`。[LoopHint.java](../src/main/java/pku/LoopHint.java) 用新的符号建立出口关系，然后移除 ghost 的变量绑定。真实变量仍可共享同一个未知项，因此 E-graph 能继续利用已经证明的关系。

## 两边都可以写表达式

[HiddenSteps.java](../experiments/loops/a1/HiddenSteps.java) 每轮将 `n` 除以二。程序不记录已经执行了多少轮，证明也不需要额外的计数器。

```java
int n = args.length;
int x = 0, y = 0;
//@ invariant x * x == 4 * y
while (n > 0) {
    y = y + x + 1;
    x = x + 2;
    n = n / 2;
}
Benchmark.testSign(1, x * x - 4 * y);
```

```sh
python tools/compare.py --polynomial on --loops verify --case experiments/loops/a1/HiddenSteps.java
```

```text
a1-HiddenSteps INVARIANT 10 VERIFIED
a1-HiddenSteps | 1 | +-0 | 0 | narrower
```

1. **初始条件**。只使用入口赋值，检查 `0 * 0 == 4 * 0`。
2. **归纳保持性**。为循环头的 `x` 和 `y` 创建新符号，在证明图里合并 `x*x` 和 `4*y`。沿循环体执行一步，需要证明 `(x+2)*(x+2) == 4*(y+x+1)`。展开后两边分别为 `x*x + 4*x + 4` 和 `4*y + 4*x + 4`。用已知等式替换前者中的平方项，就得到相同的多项式。
3. **正常出口**。用一组独立的出口符号表达已验证的等式。`x*x` 和 `4*y` 属于同一等价类，二者相减得到零。若随后执行 `y++`，相同的查询会得到负数，因为等式描述的是赋值前的值。

也可将注解写成 `4*y == x*x` 或 `0 == x*x - 4*y`。若改成 `x*x == 3*y`，初始条件仍能通过，但保持性验证会返回 `UNKNOWN preservation`。

另一个例子 [Radius.java](../experiments/loops/a1/Radius.java) 每次把 `(x, y)` 变为 `(-y, x)`，直接用 `x*x + y*y == r*r` 就能证明平方和不变。在零次迭代的出口，`y*y` 暂时为零。分析器会保留它的符号表达式，以便与后续出口合流。

### 等式乘上额外因子

[Scaling.java](../experiments/loops/a1/Scaling.java) 将面积乘以 `n²`，将体积乘以 `n³`，不变量是 `area * area * area == volume * volume`。更新后要证明 `area³·n⁶ == volume²·n⁶`。

展开后的单项式中可能没有独立的 `area³` 子节点。验证器按重数匹配三个 `area` 因子，剩下六个 `n`。由于 `area³ - volume²` 已知为零，可以从 `area³·n⁶` 中减去 `n⁶·(area³ - volume²)`，得到 `volume²·n⁶`。这个方向允许 `n == 0`，不能反过来把未知因子从等式两侧约掉。

```sh
python tools/compare.py --polynomial on --loops verify --case experiments/loops/a1/Scaling.java
```

### 多条等式怎样一起使用

E-graph 本身就支持传递性和同余性。比如合并 `a == b`、`b == c` 后，两个已有的节点 `a*z` 和 `c*z` 也会合并。多项式规则进一步处理需要构造中间项的推导。

[SharedFactor.java](../experiments/loops/a1/SharedFactor.java) 同时声明两条不变量。

```java
//@ invariant x * y == a
//@ invariant x * z == b
```

查询是 `a*z - b*y`。这里代码里没有 `x*y*z`，逐条把 `x*y` 换成 `a`、把 `x*z` 换成 `b` 都无法直接改写查询。验证器找到两条规则的公共倍式 `x*y*z`，构造下面的差式。

```text
z*(x*y - a) - y*(x*z - b) = b*y - a*z = 0
```

这条推导也适用于 `x == 0`。新关系可以继续与其他等式结合。验证器重新索引已经出现的表达式，同一等价类的合并会传播到父节点。去掉任一条前提后，本例的出口等式就失去了证明依据。

[OddFactor.java](../experiments/loops/a1/OddFactor.java) 展示另一类化简。默认可以约去等式两边的非零整数公因数。启用 `--overflow` 时，Java `int` 按模 2³² 回绕，奇数在这个环中可逆，所以 `3*x == 3*y` 可以推出 `x == y`。若系数换成 6，只能约掉其中的 3。取 `x = 0`、`y = Integer.MIN_VALUE` 就能看到 `2*x == 2*y` 成立而 `x != y`。

```sh
python tools/compare.py --polynomial on --loops verify --case experiments/loops/a1/SharedFactor.java
python tools/compare.py --polynomial on --loops verify --case experiments/loops/a1/OddFactor.java
```

## 运行

在仓库根目录执行。已经构建过旧版本的用户也需要重新构建。

```sh
python tools/build.py
python tools/compare.py --polynomial on --loops verify --case experiments/loops/a1/Balance.java
python tools/compare.py --polynomial on --loops verify --extra --report results/loops-verify.json
python tools/compare.py --polynomial on --loops verify --report results/loops-verify-public.json
python tools/test_loops.py
```

每次循环对照都使用同一份字节码，前后两次均开启 E-graph，只有后一次读取注解。省略 `--loops` 时仍按原来的方式比较 E-graph 本身。加上 `--loops` 后，`--extra` 对应专门的循环样例集。

| 模式 | 行为 |
| --- | --- |
| `--loops assume` | 含 ghost 的组仍须验证。其他组信任能解析和定位的注解，标记为 `ASSUMED`。错误等式可能导致错误结论，仅用于实验。 |
| `--loops verify` | Phase 2。仅采用 `VERIFIED` 的注解组。未能证明时报告 `UNKNOWN`，忽略该组注解，沿用原分析。 |

### 编写注解

- 在 `main` 的 `while` 或 `for` 前写一行或多行 `//@ invariant`。使用独立的整数局部变量和简单条件，如 `i < n`。建议先把 `args.length` 读入 `n`。
- 等式两边都支持整数、变量、括号、一元负号、加减和乘法。例如 `a*b == c*d`、`3*x == 2*y`、`x*x + y*y == r*r`。多条等式可以共用左侧或互相引用。所有等式必须分别通过初始检查，每条回边也必须保持整组等式。
- 有限集合使用 `i in {0,1,2}`，最多 16 个不同的值。集合必须覆盖最后一次条件检查时的计数器值。当前同一循环只支持一个有限集合或一组等式。
- 也可以传入单独的 `.inv` 文件，用原 Java 源文件中从 1 开始的循环行号标定位置。公开测试使用 [experiments/hints](../experiments/hints) 下的文件，课程测试及答案保持原样。

例如 [LoopAllocation.inv](../experiments/hints/a3/LoopAllocation.inv) 包含 `22: i in {0,1,2}`。可显式指定注解文件。

```sh
python tools/compare.py --polynomial on --loops verify --case build/handout/tests/a3/LoopAllocation.java --hints experiments/hints/a3/LoopAllocation.inv
```

单独运行 Tai-e 时需在 `-jar` 前传入 `-Dpku.loops=verify` 和 `-Dpku.hints=path/to/case.inv`。源码注释由 Python 启动器提取，class 文件本身没有这些注释。自建测试遵循课程目录与命名约定，放在 `a1` 等目录，并提供同名的 `.out` 文件。

## 如何验证

1. [LoopHint](../src/main/java/pku/LoopHint.java) 利用调试行号和指向条件判断的回边匹配循环。表达式按变量名解析到 IR 中唯一的整数局部变量。
2. [InvariantVerifier](../src/main/java/pku/InvariantVerifier.java) 先从程序入口符号执行到循环头，检查初始状态。这里不允许假设候选等式。
3. 对归纳步骤在单独的 E-graph 中创建任意满足全部候选式的符号状态。检查循环体的每条回边，包括 `continue`。无法决定的分支同时探索两边。有限集合逐个检查每个可能的头部值。退出边不要求重新建立不变量。
4. 例如 `a+b == 0` 的初值是 `0+0`，保持性化简为 `(0-t+1)+(t-1) == 0`。多项式系数遵循 `--overflow` 选定的整数语义。验证不依赖 SMT。
5. 验证只使用静态推理，不枚举程序输入。初始条件未通过时报告 `UNKNOWN initiation`，归纳保持性未通过时报告 `UNKNOWN preservation`。例如将 Balance 的注解改成 `a-b == 0`，在假设 `a=b=t` 下，下一轮的差化简为 `(t+1)-(t-1)=2`。因此验证器不会采用这条注解，也不推断具体输入能否到达这条路径。

## 如何定位卡住的等式

`--loops verify` 在第一条无法完成的证明义务处停止。终端和 JSON 的 `after[程序名].invariants` 会同时显示诊断。可以单独建立 `blocked.inv`，写入 `11: a - b == 0`，再对 [Balance](../experiments/loops/a1/Balance.java) 运行以下命令。

```sh
python tools/compare.py --polynomial on --loops verify --case experiments/loops/a1/Balance.java --hints blocked.inv --report results/blocked.json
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

[MySolver](../src/main/java/pku/MySolver.java) 的 `bindExit` 只在循环条件判假、从正常出口离开时使用已验证的等式。`break` 可能跳过保持性检查所依赖的更新，因此直接走原有控制流。

### 为什么要保留循环前的表达式

设入口处 `n` 的表达式是 `A`，`b = 2*n`，ghost 快照 `saved` 保存 `n`。即使循环体有 `n++; n--;`，执行完这两步后，E-graph 仍可能知道 `n` 的值是 `A`。如果验证 `n == saved` 后把 `n` 直接改绑到新符号 `S`，查询 `2*n - b` 就变成 `2*S - 2*A`。图中仍有 `2*A`，但缺少 `S == A`，无法推出零。

此时 `bindExit` 保留当前状态中已知的 `A`，同时记录出口符号 `S` 作为另一种表示。它只在当前出口边上代入已知值，避免把某条路径上的等式传播到其他路径。

### 同一循环的多次调用

假设两个调用点分别调用 `main`，同一个循环先后把 1 和 2 写入静态字段，调用者每次都读出并保存结果。若两次都用同一个出口符号 `S`，相减时就可能错误地把 `2 - 1` 化简成 `S - S == 0`。

[LoopHint.exit](../src/main/java/pku/LoopHint.java) 按调用历史为同一循环分别建立出口符号，例如 `S1` 和 `S2`。工作列表重访同一上下文时复用原符号。如果调用历史达到截断上限，或调用点位于可能反复执行的循环中，`singleInvocation` 无法确认该上下文只对应一次调用。`bindExit` 此时跳过出口等式，保留普通工作列表算出的结果。手写等式和自动推导都遵循这条规则，见[回归测试](../tools/test_ghosts.py)。

### 有限集合分区

有限集合采用另一种机制。`partition` 按已知循环计数器值区分工作列表上下文、调用和分配点。离开循环时重新合流。值未知或不属于给定集合时退回普通合流，不静默删除可行路径。由此可以在同一个分配点区分不同迭代产生的对象。

## 本地结果

下表记录提交 `aa6661e` 时手写注解的实验，基线开启 E-graph，未加循环提示。加入整数区间后的公开集和自动推导结果见[最新评测](evaluation.md)。

| 测试 | 程序 | 查询 | 更精确 | 不变 | 退化 |
| --- | ---: | ---: | ---: | ---: | ---: |
| A1–A5 公开数据 | 75 | 258 | 2 | 256 | 0 |
| 循环专项 | 11 | 13 | 12 | 1 | 0 |

公开数据中有 6 个程序带独立注解，全部通过验证。A3 的 `LoopAllocation` 查询 2 和 3 从 `{1,2}` 缩到 `{2}`，两个模式得分都为 150/150。收益来自按计数器区分迭代。其余已标注公开程序的查询没有变化。遍历公开答案下界后，仍有 3 个查询未达到下界，分别是 `ReuseAfterKill#1`、`AliasOverlap#6` 和 `FieldCarry#7`。这三处不涉及循环。

| 专项程序 | 变化 |
| --- | --- |
| [Balance](../experiments/loops/a1/Balance.java) | `a+b` 和 `c+1` 分别从 `+-0` 变为 `0` 和 `+` |
| [HiddenSteps](../experiments/loops/a1/HiddenSteps.java) | 由 `x*x == 4*y` 推出差为零，不需要额外的循环计数器 |
| [SharedFactor](../experiments/loops/a1/SharedFactor.java) | 两条乘积等式联合推出 `a*z - b*y == 0` |
| [OddFactor](../experiments/loops/a1/OddFactor.java) | 约去公共奇数系数 3，推出 `x - y == 0` |
| [Scaling](../experiments/loops/a1/Scaling.java) | 识别带有额外因子 `n⁶` 的等式，面积的立方与体积的平方之差为零 |
| [Radius](../experiments/loops/a1/Radius.java) | 验证旋转后平方和不变，查询从 `+-0` 收窄到 `0` |
| [Offsets](../experiments/loops/a1/Offsets.java) | 两条计数器等式共同推出 `a+b == 0` |
| [Squares](../experiments/loops/a1/Squares.java) | 验证奇数和等于平方，`square-i*i` 得到 `0` |
| [ContinueBalance](../experiments/loops/a1/ContinueBalance.java) | 两条回边上都保持等式，输出 `0` 和 `+` |
| [BalanceBranch](../experiments/loops/a1/BalanceBranch.java) | 排除循环后不可达的赋值，答案变为 `+` |
| [BreakBalance](../experiments/loops/a1/BreakBalance.java) | 正常退出得到 0，提前退出可能得到 1。合流后仍为 `+-0`，保留了两种可能性 |

## 当前边界

允许任意两侧的多项式表达式，不保证所有真等式都能被证明。多项式索引按次数和符号编号选定替换方向，每次只减去已知为零的多项式与整系数单项式的乘积，每次化简最多执行 32 次替换。每张图最多保存 64 条多项式规则，最多检查 256 对规则。启用 `--overflow` 时系数遵循 Java `int` 回绕语义，例如从 `2*x == 2*y` 不能直接推出 `x == y`。无法证明时保留 `UNKNOWN` 和阻塞目标。

验证器面向课程子集，只处理入口方法中可唯一定位的简单循环头。复杂条件、异常处理、嵌套循环、依赖前一循环的证明、同名变量和分支条件推理均有限制。每组证明最多访问 4096 条 IR 指令，超限返回 `UNKNOWN`。不能建模的整数赋值使用新的未知值。没有进行自动不变量发现，也没有证明整个分析器对任意 Java 程序都可靠。
