# Making Every Graph Clustered — Lean 4 形式化

这个工程对应随包的 [论文原稿](paper/manuscript.tex)。三个主定理的证明入口如下。完整的 16 条定理、引理和命题对照见 [COVERAGE.md](COVERAGE.md)。

| 论文 | Lean 声明（命名空间 `ClusterAnalysis`） | 结论 |
| --- | --- | --- |
| 定理 1.1 | `finite_inequality`、`best_real_constant` | 任意有限简单图满足 τ² ≤ nP；等号当且仅当它是团的不交并。每个实数 c < 1 都有反例使 τ² > cnP。 |
| 定理 1.2 | `deterministic_algorithm` | 从单点划分开始的确定性局部搜索返回一个划分，代价平方不超过 nP。对 n ≥ 1，计数实现使用至多 198n⁵ 个所定义的单位操作。 |
| 定理 1.3 | `finite_structure_iff` | 对每个 n 给定 n 个顶点的图，若 τ/n² → δ > 0，则 τ²/(nP) → 1 当且仅当存在正整数 k，使 δ = 1/(4k) 并满足论文的 Qₖ。 |

## 复核

需要 Git 和支持项目所指定版本的 Lean 工具链。用 elan 安装 Lean 的环境会读取 `lean-toolchain` 并自动选择 Lean 4.32.0。首次构建需要联网获取锁定的依赖。进入解压得到的 `MakingEveryGraphClustered` 目录运行

```bash
python3 verify.py
```

脚本依次核对全部证明模块均由总入口导入、构建工程、审计公理、运行两个有限图例子。也可以分别运行

```bash
lake build
lake env lean Audit.lean
lake env lean --run Example.lean
```

如需让 Lean 内核对两个项目库的编译声明逐一重放，运行 `python3 verify.py --kernel-replay`。验证器使用 Lean 自带的 `Lean.Environment.replay`，只加载一次外部依赖，然后按导入顺序重放各项目模块。本次复核的结果与环境见 [VERIFICATION.txt](VERIFICATION.txt)。为缩短首次构建时间，磁盘充足时可先用 `lake exe cache get` 下载 mathlib 的预编译缓存。

## 怎样读形式化声明

- [有限图](Clustered/Graph.lean) 使用顶点集 `Fin n`、对称布尔邻接和无自环条件。划分用顶点的块标签表示。`paths` 对三元子集各计一次，`cost` 对需要改动的无序顶点对各计一次，`tau` 对所有划分取最小值。因此 1.1 中的常数与论文相同。
- [定理 1.1、1.2](ClusterAnalysis/FiniteTheorems.lean) 汇总有限结果。[算法实现](Clustered/Algorithm.lean) 按固定顺序选第一个改进操作。[计数实现](Clustered/ProbeCount.lean) 证明同一输出并计入邻接和标签访问、向量条目和扫描。复杂度采用邻接矩阵随机访问和单位代价的算法模型。每次运行还能提取具体的编辑边表；`Graph.solveEdits_spec` 证明按表修改后确实得到团的不交并。
- [定理 1.3](ClusterAnalysis/Main.lean) 直接量化有限图序列。假设只有正极限及编辑密度向该极限收敛。`PropertyQ` 提供随 n 变化的实际划分。它约束每块大小、每对不同块之间的总边数，以及每个块内所有矩形的偏差。固定块数 k 时可以采用共同的误差上界，相关量分别为 o(n) 和 o(n²)。在 δ > 0 的条件下，分母 nP 最终为正，代码也证明了相对误差表述与实数比值表述的等价。
- [graphon 定义](ClusterAnalysis/Basic.lean) 中的 τ 是所有可数可测分数划分的代价下确界，未分配的质量保留为 dust。q 通过三重积分定义。代码证明最优划分存在、保测拉回不变性、纯化、四个操作的积分恒等式、等号时的误差度条件和最终等大块分类。与有限图衔接时保留了重复采样同一顶点带来的边数修正。
- [极值函数](ClusterAnalysis/ExtremalFunction.lean) 中的 f(δ) 由真正的有限图序列可达到的密度对定义。工程证明其最小值可达、正密度下 f(δ)=δ² 的充要条件，并验证不等大半密度块的构造和对应的三次矩最小化命题。原稿末尾把其余密度的精确公式列为 Problem 5.1。`conjecturedExtremalFunction` 保存该问题的命题；`proposed_profile_upper` 给出构造方向的已证上界。

## 依赖和公理

Lean 版本由 `lean-toolchain` 固定。graphon 库版本由 `lakefile.toml` 固定，mathlib 及间接依赖的 Git 提交在 `lake-manifest.json` 中。论文引用的 graphon 紧性和计数引理使用该库中已有的机器证明。跨底空间割距离通过共同底空间上的保测拉回来处理。完备化空间另有直接证明：`Completion.exists_optimal_completed_square` 给出最优划分，`Completion.rigidity_completed_square` 给出正等号分类；核可以只对完备化后的乘积测度可测。证明中也使用 mathlib 的实分析、测度论和概率论。`Audit.lean` 检查两个项目库内所有已编译声明的传递公理，包括私有引理和所用外部库定理，对任何项目自立公理或白名单之外的依赖直接报错。允许的基础公理是 `propext`、`Classical.choice` 和 `Quot.sound`。

`Clustered.lean` 汇集有限组合模块，`ClusterAnalysis.lean` 汇集全工程。从其他 Lean 文件使用这些结果时，写 `import ClusterAnalysis` 即可。
