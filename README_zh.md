# EGraph Static Analysis

[English](README.md) · [实现原理](docs/architecture.md) · [实验结果](docs/evaluation.md) · [测试程序](experiments)

这个项目在 [sa-lab-handout](https://github.com/Flying2019/sa-lab-handout) 的 Lab A 上实现了一个基于 Tai-e 的 Java 静态分析器。它用 **E-graph（等价图）** 记录表达式之间的等式，提升整数符号分析的精度，并通过分支筛选缩小指针可能指向的对象集合。

## 从一个例子开始

下面三行来自 [Identities.java](experiments/a1/Identities.java)。

```java
int a = args.length - 4;
int b = a + 7;
int c = 7 + a;
```

如果只知道每个变量可能为正、负或零，两次读取同一个值之间的关系就容易丢失。E-graph 能证明 `b` 和 `c` 属于同一个等价类，即使不知道 `a` 的符号，也能确定 `b - c` 恒为零。

| 查询 | 原符号分析 | 启用 E-graph |
| --- | --- | --- |
| `a - a` | 正、负或零 | 零 |
| `b - c` | 正、负或零 | 零 |
| `b - a` | 正、负或零 | 正 |

## 只用 JDK 运行示例

在仓库根目录用 JDK 17 运行以下两条命令。[独立示例](src/test/java/pku/EGraphDemo.java) 会检查五条等式和一个整数除法反例，不需要下载课程框架。

```sh
javac --release 17 -encoding UTF-8 -d build/demo src/main/java/pku/IntEGraph.java src/test/java/pku/EGraphDemo.java
java -cp build/demo pku.EGraphDemo
```

## 复现实验

完整实验需要 Git、Python 3.10 以上版本和 JDK 17。[构建脚本](tools/build.py) 会把[固定版本的课程框架](https://github.com/Flying2019/sa-lab-handout/tree/701310fe946ce4816132a924f26eed3f10f8fa52) 导出到 `build/`，接入分析器，再调用 Gradle Wrapper。首次构建需要访问 GitHub 和 Gradle 依赖源。

```sh
python tools/build.py
python tools/compare.py --extra --report results/extra.json
python tools/compare.py --report results/public.json
```

如果本地已有课程 Git 仓库，第一条命令可以改成 `python tools/build.py --source ../sa-lab-handout`。已缓存 Gradle 和依赖时可以加 `--offline`。脚本只读指定的历史提交，原工作区的未提交修改不会进入构建。修改 Java 源码后需重新构建。

| 测试集 | 程序数 | 查询数 | 严格缩小 | 不变 | 退化 |
| --- | ---: | ---: | ---: | ---: | ---: |
| A1–A5 公开测试 | 75 | 258 | **20** | 238 | 0 |
| 自建专项测试 | 8 | 42 | **35** | 7 | 0 |

公开测试的两次得分都是 **150/150**。评分器允许同一个查询有多种正确答案，逐个比较返回集合才能看出精度变化。自建用例专门覆盖重写规则，单独报告。详见[实验结果和限制](docs/evaluation.md)。

## 代码导读

- [IntEGraph.java](src/main/java/pku/IntEGraph.java) 用并查集、哈希索引和重建维护等价类，通过有界多项式规范化识别 Java `int` 表达式的等价写法。
- [MySolver.java](src/main/java/pku/MySolver.java) 让等式信息随局部赋值、调用和堆读写传播，合流时只保留所有输入状态都能证明的等式。
- [compare.py](tools/compare.py) 用同一份编译后的测试输入，分别关闭和开启 `-Dpku.egraph`，对照每个查询的输出。

## 来源

本仓库包含 E-graph 扩展、Lab A 分析器和自建用例。课程讲义、评测器、Tai-e 和 Lab B 解答均未打包进来。实现使用课程集成的 [Tai-e](https://github.com/pascal-lab/Tai-e)，设计参考了 [egg 论文](https://doi.org/10.1145/3434304) 和 [egg 原仓库](https://github.com/egraphs-good/egg)，运行时不依赖 Rust。详见[上游项目说明](docs/upstream.md)。
