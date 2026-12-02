# 逐条形式化验证结果

数学原文：`paper/unpacked/Shiu-family-gaps-Zhou-Li.tex`，与工作区既有 TeX 的 SHA-256 均为 `BC040FD82D8E00F4F93EB8E78E97457CB417F14CB03985D1E86EA6441EDFDD51`。PDF 与既有副本的 SHA-256 均为 `1B303A0256DF490A06E6EFEC9AF471A91F4B201BAF3AEE09244B4D287E9C6AB1`。TXT 提示词已完整读取并原样复制到 `paper/`，用于确定验收范围；数学命题以 TeX 为准。

| 论文命题（TeX 行号） | Lean 定理名 | 验证状态 | 所用假设或说明 |
|---|---|---|---|
| 两平方和数集合及严格后继（51–53） | `IsSumTwoSquares`, `nextSum_spec`, `nextSum_le` | 已通过 | `IsSumTwoSquares` 用非负整数坐标；并证明与整数坐标等价。 |
| 按数值递增去重的 `q_k`，及充分大下标对应（51–53、187–190） | `qSeq_strictMono`, `qSeq_covers`, `qSeq_eventually_iff` | 已通过 | 无论文外假设。 |
| 格点恒等式与最近平方误差（83–106） | `lattice_identity`, `nearby_square`（定理 1 文件内部） | 已通过 | 非平方情形的一般证明。 |
| 平方情形 `q+96` 与 `m=14,34,62`（108–137） | `square_shift_96`, `theorem1_strong` | 已通过 | 三个边界实例仅用核验后的有限计算。 |
| 定理 1 强式：`q<S≤q+m`，且 `S=x²+y²`（72–78） | `theorem1_strong`, `theorem1_integer_witness` | 已通过 | 任意偶数 `m≥4`。 |
| 定理 1 间距上界与插入数（72–78） | `theorem1_gap_le_m`, `theorem1_gap_le_two_m`, `theorem1_intervening` | 已通过 | 任意偶数 `m≥4`。 |
| `20` 的后继为 `25`，正偶数中唯一相邻情形（77–78、138–139） | `nextSum_20`, `theorem1_candidate_iff_m2` | 已通过 | 用有限枚举排除 `21,22,23,24`。 |
| 定理 2 的全局条件到共同 `M` 的必要性（187–198、261–270） | `globalBound_implies_fiveFamilyCondition` | 已通过 | 固定 `A>2`；故覆盖论文 `2<A≤8/3`。 |
| 指定起点以外的统一估计（201–258） | `offFamily_gap_bound_all` | 已通过 | 对所有充分大整数 `n=q+1`，不要求 `q` 本身属于两平方和数；两重整数平方根分解、阶梯顶点和三段参数估计均为一般证明。 |
| 定理 2 的完整充要条件（187–276） | `theorem2_equivalence` | 已通过 | 固定任意实数 `2<A≤8/3`；这是条件的等价性，不宣称全局界已无条件成立。 |
| `c=0` 的全部偶数参数短区间条件（197–198） | `theorem1_czero_shortInterval` | 已通过 | 由定理 1 强式推出。 |
| 第三节族内估计、极限和数值实例（154–175） | `phi_q0_gt`, `family_gap_lt_phi_sub_two`, `family_gap_lt_phi_sub_five_thirds`, `theorem1_gap_lt_sqrt2_root`, `q0_ratio_tendsto`, `m_over_root_q0_tendsto`, `classical_gap_ratio_tendsto`, `example_2862_interval` | 已通过 | 无条件族内结果；极限沿 `m=2k`、`k→∞`。 |
| 假设 H 下从 Shiu 定理到 `b_k=o(m)`（168） | `shiu_conditional_gap_over_m_tendsto_zero` | 条件通过 | 显式前提 `ShiuTheorem1Bound` 精确陈述 [Shiu 2019, Theorem 1](https://math.colgate.edu/~integers/t48/t48.pdf) 的结论；未在 Lean 中证明 Hypothesis H 蕴含该外部定理。 |
| 附记的五类公差 250 子列（279–293） | `appendix_progression` | 已通过 | 使用显式整数坐标，未依赖外部两平方和判别定理。 |
| `c=1,2,3,4` 的所有充分大允许参数的短区间条件（197–198、279–293） | 无 | 原文未证 | 附记仅给各类一条公差 250 的子列；不能推出全体参数。 |
| `A=8/3` 的无条件全局间距上界（197–198） | 无 | 原文未证 | 由 `theorem2_equivalence`，尚需上一行的全体参数条件；这是论文明确留下的问题。 |

最终 `lake build` 成功（8568 个构建任务、零编译错误或警告），见 `logs/build.log`。`logs/axioms.log` 记录 23 条主要定理的 `#print axioms`，只出现 Lean 的标准基础公理 `propext`、`Classical.choice`、`Quot.sound`。全部 9 个交付 Lean 模块未含 `sorry`、`admit`、自设 `axiom`、`native_decide` 或 `unsafe`；9 个锁定依赖的本地提交均与 `lake-manifest.json` 一致。
