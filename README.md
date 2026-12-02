# Erdos222：两平方和数间距的 Lean 4 验证

**Gaps following sums of two squares in a family of Shiu**  
Yuxuan Zhou and Rundao Li · [Preprint on Zenodo](https://doi.org/10.5281/zenodo.24742548)

This work answers Jameson's question about gaps between sums of two squares in Shiu's family, a special case related to Erdős problem 222. Wu found an intervening sum of two squares for every even m from 4 to 8000. We prove that one exists for every even m ≥ 4 and that the gap from each such starting value to the next sum of two squares to the next sum of two squares is at most m. This repository contains the Lean 4 formalization.

本项目对随附论文的命题逐项进行形式化验证。数学原文是 `paper/unpacked/Shiu-family-gaps-Zhou-Li.tex`；同目录的 PDF 用于核对排版。`paper/Erdos222_Lean4_Codex_Prompt.txt` 是交付要求，不作为数学公理。逐条结果、假设和未完成部分见 `VERIFICATION.md`。

定理 2 的充要关系已形式化；这不等于证明 `A=8/3` 的无条件全局界。论文对 `c=1,2,3,4` 只给出满足短区间条件的等差子列，尚未覆盖所有充分大允许参数。

## 固定版本

- Lean 4：`leanprover/lean4:v4.31.0`，见 `lean-toolchain`。
- mathlib：`v4.31.0`，见 `lakefile.toml`；依赖的具体提交见 `lake-manifest.json`。
- 需要 `elan`、Git 和可连接依赖源的网络；Windows 安装后请重新打开终端，使 `PATH` 更新。

## 复现

在项目根目录运行：

```powershell
lake exe cache get
lake build
lake env lean Erdos222/Audit.lean
```

Windows PowerShell 也可运行 `./verify.ps1`，顺序执行上述命令并将输出写入 `logs/`。

`lake build` 是全部交付模块的默认构建入口。`Audit.lean` 中的 `#print axioms` 会列出主要定理依赖的公理。实际运行记录保存在 `logs/`。

`Erdos222/Basic.lean` 是最小的 mathlib 导入示例；`Erdos222/Defs.lean` 定义两平方和数、严格后继及五类起点。
