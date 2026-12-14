# 多项式根筛中的间隙上界（Lean 4 无条件形式化）

> [English README](README.md) · [中文论文 PDF](paper/root_sieve_paper_zh.pdf) · [英文论文 PDF（19 页）](paper/root_sieve_paper.pdf) · [独立复验指南](verify/AGENT_VERIFY_GUIDE.md)

本仓库包含**多项式根筛超对数节省上界**（涵盖任意次数 $\ge 2$ 且无固定素因子的不可约整系数多项式、$X^2+1$ 显式情形及第 8 节固定数域范数多项式等价与统一界）的 **Lean 4.36.0 无条件形式化证明**、**214 份本地 Lean 源码**、**19 页英文论文**、**中文完整版论文**以及**零 Mathlib 依赖离线内核回放工具**。

本仓库是 [`jacobsthal-superlogarithmic-lean`](https://github.com/xiao-qiu-qiu/jacobsthal-superlogarithmic-lean) 的多项式根筛与数域范数姊妹篇。

---

## 核心定理

固定在 $\mathbb{Q}$ 上不可约、次数 $d \ge 2$ 且无固定素因子的整系数多项式 $f \in \mathbb{Z}[T]$，记 $\nu_f(p)$ 为 $f$ 模 $p$ 的不同根个数。

1. **一般不可约多项式（推论 2 / `polynomial_cover`、`polynomial_saving`、`polynomial_values`）：** 存在仅依赖于 $f$ 的常数 $c_f, C_f > 0$，使得对一切 $k \ge 3$、任意至多 $k$ 个不同素数集合 $P$、每个素数处任选至多 $\nu_f(p)$ 个禁用剩余类 $R_p \subset \mathbb{Z}/p\mathbb{Z}$ 以及任意整数起点 $b \in \mathbb{Z}$，被完全覆盖的连续整数长度 $m$ 均满足
   $$m \le C_f k^2 \exp\!\big(-c_f(\log\log k)^2\big).$$
   特别地，对任意 $\omega(N) \le k$ 的正整数 $N$，每段长于该界的连续整数中必含整数 $n$ 使 $\gcd(f(n), N) = 1$。
2. **$X^2 + 1$ 显式情形（`quadratic_cover`、`quadratic_values`、`quadratic_saving`）：** 模 2 容量为 1，模 4 余 1 素数容量为 2，模 4 余 3 素数容量为 0（并对所有 $\gcd(b, N) = 1$ 的 $n^2 + b^2$ 一致成立）。
3. **固定数域范数等价与统一界（命题 5 / `norm_interval_iff`、`norm_identity`、`norm_modulus`、`norm_saving`）：** 对任意固定次数 $d \ge 2$ 的数域 $K$，在排除小素数 $p \le d$ 及坏判别式素数并要求 $(N, [\mathcal{O}_K : \mathbb{Z}[\alpha]]) = 1$ 的条件下，变动整生成元 $\alpha \in \mathcal{O}_K$ 的范数覆盖长度与任意类表覆盖长度逐区间精确等价，且超对数节省常数 $(c_K, C_K)$ 仅依赖于 $K$、与 $\alpha$ 的高度或判别式无关。

---

## 全展开的顶层 Lean 声明

在 [`lean/src/PolynomialSaving.lean`](lean/src/PolynomialSaving.lean) 中，`RootSieve.polynomial_cover` 直接用 Mathlib 原生 `Set.ncard`、`ZMod`、`Polynomial.eval`、`Real.exp` 与 `Real.log` 展开全部条件；`RootSieve.polynomial_saving` 同时证明了最大覆盖长度 `H f k` 为真最大值（`IsGreatest`），杜绝 `sSup` 退化漏洞；[`lean/src/NormIdentity.lean`](lean/src/NormIdentity.lean) 中的 `norm_modulus` 直接使用 Mathlib 原生 `Algebra.norm ℤ` 与子环指数。全部 49 项审计入口见 [`lean/src/FinalAudit.lean`](lean/src/FinalAudit.lean)。

---

## 一行命令离线内核复验（无需 Mathlib / Lake）

从本仓库 **GitHub Release (`v1.0.0`)** 下载 147 MB 离线包 `root-sieve-lean-4.36.0.zip`（自带 `proof.jsonl`、全部 500+ 份源码与校验脚本），解压后在包目录用官方 **Lean 4.36.0** 与 Python 3 运行：

```bash
python InspectExport.py proof.jsonl --replay --checker /path/to/lean-4.36.0/bin/leanchecker
```

预期退出码为 `0`，`proof.jsonl` SHA-256 精确匹配 `5e8048d2f79c6c609b8553debe14a0a2d2591de6ffa831dbabfcdf8ea0b0e70f`，74,011 条定理记录与 49 项审计目标全部存在，公理清单严格为 `Classical.choice, Quot.sound, propext`，且 `leanchecker` 输出 `Lean default kernel accepts the solution`。详细防作弊清单见 [`verify/AGENT_VERIFY_GUIDE.md`](verify/AGENT_VERIFY_GUIDE.md)。

---

## 诚实边界说明

1. **常数非显式**：$c_f, C_f > 0$（及 $c_K, C_K > 0$）为存在量，未给出显式数值。
2. **形式化与论文扩展范围**：Lean 4 形式化覆盖全部核心多项式定理（`polynomial_*`、`quadratic_*`）与第 8 节数域范数定理（`norm_*`），不带额外例外集（$E = \varnothing$）；论文第 6 节的零相对密度抽象例子及第 7 节含任意例外集 $E$ 的加强版（定理 3 / N3–N4）为纸笔核查扩展。
3. **不是无限制理想覆盖**：去掉子环指数条件 $(N, [\mathcal{O}_K : \mathbb{Z}[\alpha]]) = 1$ 会使平均容量超过 1（如 $\mathbb{Q}(i)$ 为 $3/2$），退出一维筛框架。
4. **同行评议**：Lean 内核验证保证标准三公理下的逻辑严密性，外部数学同行评议与优先权核实保持开放欢迎。

---

## AI 贡献声明与致谢

> 本研究采用人机协作的研究模式。核心数学证明的探索、推导、改进与 Lean 4 形式化主要由 AI 系统（GPT-6.3-Astra，经由 Dots 与 Codex）完成（*developed primarily by AI systems*）；**Gemini 4 Neon**（Antigravity）协助完成了顶层声明与公理独立审查、离线复验包与指南整理、英文定稿修订、中文论文编校及开源仓库构建。人类作者负责选题、研究方向引导、工作流编排、独立复验组织、学术规范审查与论文整理，并对最终发表成果承担责任。

特别致谢 Lean 4、Mathlib、[Goldbach 证明仓](https://github.com/CGandGameEngineLearner/goldbach-proofs)、**`lixiang90`** 的 [`AnalyticNumberTheory-Lean`](https://github.com/lixiang90/AnalyticNumberTheory-Lean) 以及我们已发布的 [`jacobsthal-superlogarithmic-lean`](https://github.com/xiao-qiu-qiu/jacobsthal-superlogarithmic-lean) 筛法与网格模块。
