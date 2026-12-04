# 原稿与 Lean 声明对照

原稿为 [paper/manuscript.tex](paper/manuscript.tex)。下表中 `CA` 表示 `ClusterAnalysis`，`CG` 表示 `Clustered.Graph`。定理 1.1 的锐性对每个实数 c < 1 量化。定理 1.3 的结论对整个图序列成立。

| 论文编号及 TeX 标签 | 机器检查的内容 | 入口 |
| --- | --- | --- |
| 定理 1.1 · `thm:main` | τ² ≤ nP、有限等号分类、常数 1 最优 | `CA.finite_inequality`、`CA.best_real_constant` |
| 定理 1.2 · `thm:algorithm` | 确定性算法的划分、代价、O(n⁵) 运算上界 | `CA.deterministic_algorithm`、`CG.solve_bound`、`Clustered.Probes.solve_refines`、`Clustered.Probes.solve_probes` |
| 定理 1.3 · `thm:structure` | 正编辑密度下渐近等号与 δ=1/(4k) 及 Qₖ 的双向等价 | `CA.finite_structure_iff`；必要方向另见 `CA.finite_structure_forward` 和 `CA.structure_necessity` |
| 引理 2.1 · `lem:identity` | 任意划分的四项加权代价变化与诱导路径计数恒等式 | `CG.counting_identity` |
| 引理 3.1 · `lem:decomposition` | 含块内缺边项和度方差项的精确分解，整数形式清除分母 | `CG.degree_variance`、`CG.decomposition` |
| 引理 3.2 · `lem:local` | 局部最优划分的误差度平方和上下界及代价上界 | `CA.local_degree_bounds`、`CG.local_bound` |
| 命题 4.1 · `prop:graphons` | 割距离的子列紧性及同态密度的计数引理 | `Graphon.compact`、`Graphon.homDensity_sub_le_of_cutDistance`；跨底空间见 `CA.varying_graphon_compact`、`CA.homDensity_common_cut` |
| 引理 4.2 · `lem:existence` | 对可数分数划分取下确界后存在达到该值的划分 | `CA.exists_optimal` |
| 引理 4.3 · `lem:graphs` | q(W_G)=(P+e)/n³，且 τ(G)/n² ≤ τ(W_G) ≤ τ(G)/n²+1/(2n) | `CA.graphStep_q`、`CA.graphStep_tau_lower`、`CA.graphStep_tau_upper` |
| 引理 4.4 · `lem:continuity` | q 和 τ 在割距离下的 Lipschitz 界，分别为 5/2 和 9/2 | `CA.manuscript_q_continuity`、`CA.tau_cutDistance_lipschitz`；`CA.q_cutDistance_lipschitz` 给出 3/2；跨底空间见 `CA.densities_common_cut` |
| 引理 4.5 · `lem:graphon-identity` | 四个实际操作的积分恒等式，含加权代价变化、4q 和误差度平方的积分 | `CA.graphon_counting_identity` |
| 引理 4.6 · `lem:equality` | τ² ≤ q；等号时所有活跃标签上的误差度恒定，普通最优划分的四种操作几乎处处保持最优 | `CA.graphon_edit_bound`、`CA.optimal_fractional_errors`、`CA.hard_optimal_equality` |
| 引理 4.7 · `lem:noblocks` | 从正等号直接推出 τ 等于边密度的一半，以及度几乎处处等于 2τ | `CA.graphon_no_blocks` |
| 引理 4.8 · `lem:rows` | 几乎所有行对的内积上界推出几乎所有单行平方范数上界 | `CA.diagonal_codegree_bound` |
| 命题 4.9 · `prop:rigidity` | 等大块模型的 τ、q、与标准模型的距离；正等号反推出可测等质量块，核在块内为 1/2、块间为 0 | `CA.balanced_graphon_values_and_distance`、`CA.positive_equality_partition` |
| 引理 4.10 · `lem:transfer` | 有限图序列的阶梯 graphon 向标准模型的割距离趋零，当且仅当 Qₖ 成立 | `CA.cutDistance_iff_propertyQ` |

## 证明中使用的模型与补充结论

- 跨底空间的割距离使用从共同概率空间出发的两个保测映射。`CA.commonCutValues_independent` 证明选取任何无原子的标准 Borel 共同底空间都会给出相同的候选距离值集合。graphon 的存在性和刚性可在标准 Borel 代表上应用；其中使用的可数生成性在声明中显式给出。对完备化乘积上的核，可直接用 `CA.Completion.exists_optimal_completed_square` 和 `CA.Completion.rigidity_completed_square`；`CA.Completion.graphon_version` 构造相应的可测版本。
- `CG.solveEdits_spec` 证明实际输出的无重复修改边表执行后得到 cluster graph，其长度平方不超过 nP。
- P₃-free 与 cluster graph 的等价以及引言中的移除界 ε²n³，见 `CA.induced_path_free_iff`、`CA.induced_removal_bound`。
- 在真实的有限均匀随机图 G(n,1/2) 上，`Clustered.RandomGraph.paths_expectation` 给出期望，`Clustered.RandomGraph.variance_bound` 给出方差界。`CA.Random.fixed_hoeffding`、`CA.Random.fixed_fourth_power`、`CA.Random.union_third_power` 证明原文固定划分和并集概率估计。`CA.Random.random_density_limits`、`CA.Random.random_ratio_limit` 分别证明两个密度同时依概率收敛以及比值依概率趋于 1。
- `CA.tau_pullback`、`CA.q_pullback`、`CA.cost_purified` 对应保测拉回不变性和在乘积空间把分数划分变成普通划分。带 dust 的标签使用 `Option ℕ`。
- 结尾关于权重的四个约束及唯一性见 `CA.FiniteWeights.necessary_equations`、`CA.FiniteWeights.valid_iff`，其中条件量化真实图、划分和三元组。
- `CG.complementary_costs`、`CG.edit_range` 给出与空图、完全图比较得到的有限图上界。`CA.attainable_iff_graphon` 与 `CA.extremalPathDensity_isLeast` 连接每个阶数的真实有限图和 graphon 极小化。`CA.extremalPathDensity_lower`、`CA.extremalPathDensity_equality_iff` 给出 f(δ) ≥ δ² 及离散等号分类。
- 对给定的任意不等大拟随机分块序列，`CA.unequal_union_limits` 给出两个密度极限 Σxᵢ²/4 和 Σxᵢ³/16。`CA.block_moments_attainable` 则证明每个可行的有限质量向量都可实现这对极限。
- `CA.exists_cubic_minimizer` 与 `CA.cubic_minimizer_shape` 给出固定维数、一次矩和二次矩约束下三次矩极小点的存在性和形状。存在两个不同正值时，较小值恰好出现一次。
- 开放问题 5.1（`prob:extremal`）的命题为 `CA.conjecturedExtremalFunction`。构造给出 `CA.proposed_profile_upper`。该问题的全区间等式没有被用作其他结论的前提。

表中编号依原稿定理环境的实际次序。对于实质相同的陈述，有些 Lean 证明使用不同的论证，例如直接比较三项积分得到 q 的连续性，或用保矩扰动得到三次矩极小点的形状。已有文献的背景介绍、参考文献和历史叙述在所附原稿中保留。
