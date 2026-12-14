# RootSieve（多项式根筛超对数节省）独立复验指南（AI Agent / 人工通用）

> **给人类朋友的懒人用法**：把本压缩包解压后，直接让你的 AI Agent（Codex / Claude Code / Antigravity / Cursor 等）读取本目录，然后复制下面这段发给它：
>
> ```text
> 请严格按照本目录下的 AGENT_VERIFY_GUIDE.md，对这份「多项式根筛超对数节省（RootSieve）」的 Lean 4.36.0 证明做一次彻底的独立复验：
> 1. 校验文件 SHA-256 并解压离线证明包 root-sieve-lean-4.36.0.zip；
> 2. 用官方 Lean 4.36.0 的 leanchecker 在清空 LEAN_PATH / LEAN_SRC_PATH 的环境下独立回放全部 74,011 条导出定理（覆盖全部 49 项审计目标）；
> 3. 逐行审查 Roots.lean、PolynomialSaving.lean、RootSaving.lean、NormIdentity.lean、NormMaximum.lean、FinalAudit.lean 以及 InspectExport.py，确认没有偷换概念、没有 sorry、没有自定义公理，并抽查导出文件与源码一致；
> 4. （可选）扫描解压目录中全部源码的 sorry/axiom/native_decide，顺手看看本机能否复编 root_sieve_paper.tex；
> 5. 最后按指南末尾的模板给我输出一份客观、挑剔的独立核验报告。
> ```

---

## 给 AI Agent 的执行规范

你的任务是扮演**极度挑剔的独立第三方审稿人**，独立核验这份宣称在 **Lean 4.36.0** 中无条件证明了：
- 一般不可约多项式根筛超对数节省 $m \le C_f k^2 \exp(-c_f(\log\log k)^2)$（`polynomial_cover`、`polynomial_saving`、`polynomial_values`）；
- $X^2 + 1$ 显式情形（`quadratic_cover`、`quadratic_values`）；
- 固定数域变动整生成元范数多项式逐区间等价与统一上界（`norm_interval_iff`、`norm_identity`、`norm_modulus`、`norm_saving`）；

的形式化证明。**不要轻信任何现成日志，必须亲手跑命令并亲眼审查顶层源码。**

整个离线内核核验只需 **Python 3** 和 **Lean 4.36.0**，**不需要**下载 Mathlib 或 Lake 缓存。

---

### 阶段 1：校验文件完整性并解压离线包

1. 对照目录中的 `SHA256SUMS.txt` 校验 `root-sieve-lean-4.36.0.zip` 的 SHA-256：
   - 预期值：`1bf1071718e3aec08f59a1340fc6b92e5f0ccd3c713fce16d414cd098efeaf4b`
2. 解压到新建干净子目录 `root_verify/`（解压出的 `proof.jsonl` 约 **905 MB**，请确保至少有 2.5 GB 磁盘空间）：
   - **Windows PowerShell**：
     ```powershell
     Expand-Archive -Path .\root-sieve-lean-4.36.0.zip -DestinationPath .\root_verify -Force
     ```
   - **macOS / Linux**：
     ```bash
     unzip -o root-sieve-lean-4.36.0.zip -d root_verify
     ```

---

### 阶段 2：准备官方 Lean 4.36.0 工具链（仅需 `leanchecker`）

导出文件 `proof.jsonl` 使用 **Lean 4.36.0（export format 3.1.0）**，必须用同版本 `leanchecker` 回放：
1. 若已有 Lean 4.36.0，运行 `lean --version` 与 `leanchecker --help` 确认。
2. 若装有 `elan`：`elan toolchain install leanprover/lean4:v4.36.0`（`bin` 通常在 `~/.elan/toolchains/leanprover--lean4---v4.36.0/bin`）。
3. 否则从 `https://github.com/leanprover/lean4/releases/tag/v4.36.0` 下载官方发布包解压。

---

### 阶段 3：审计 `InspectExport.py` 并运行空环境内核回放

1. **先通读 `root_verify/InspectExport.py`**（约 115 行纯 Python 标准库），确认：
   - 逐字节校验 `proof.jsonl` SHA-256 与 `proof.sha256` 匹配；
   - 从 `src/FinalAudit.lean` 读取全部 49 个目标定理并验证全部有证明项且无宇宙多态漏洞；
   - 严格限制公理集合恰为 `propext`、`Classical.choice`、`Quot.sound` 且无 `isUnsafe` 公理；
   - 删除 `LEAN_PATH` 与 `LEAN_SRC_PATH`，新建空白临时目录调用 `leanchecker --from-export proof.jsonl`。
2. **执行离线内核回放**（预计耗时数分钟，内存约 4–8 GiB）：
   ```bash
   cd root_verify
   python InspectExport.py proof.jsonl --replay --checker <PATH_TO_LEANCHECKER>
   ```
   （若 `leanchecker` 已在 `PATH` 中，可省略 `--checker ...`。）
3. **必须亲自确认的通过标准**：
   - 退出码 **`0`**；
   - `SHA256 5e8048d2f79c6c609b8553debe14a0a2d2591de6ffa831dbabfcdf8ea0b0e70f`；
   - `74011 theorem entries including ...`（含全部 49 个审计目标）；
   - `Axioms Classical.choice, Quot.sound, propext`；
   - `Lean default kernel accepts the solution`。

---

### 阶段 4：最核心的“防偷换概念”审查（不可跳过！）

请逐行阅读 `Roots.lean`、`PolynomialSaving.lean`、`RootSaving.lean`、`NormIdentity.lean`、`NormMaximum.lean` 与 `FinalAudit.lean`，核死下面 **6 条清单**：

1. **全展开的任意类表陈述（`polynomial_cover`）**：确认 `polynomial_cover` 直接用 Mathlib 原生 `Set.ncard {x : ZMod p | (f.map (Int.castRingHom (ZMod p))).eval x = 0}` 限制每个素数的禁用类数量，不依赖自定义 `rootsAt`；量词 `∃ c C` 在 `k, m, P, R, b` 之前选取。
2. **杜绝 `sSup` 退化漏洞（`polynomial_saving`）**：确认 `polynomial_saving` 同时断言 `IsGreatest (lengths f k) (H f k)`，保证每个 $k \ge 3$ 的最大覆盖长度真实达到而非无界退化为 `0`。
3. **实际多项式值与 $X^2 + 1$ 核对**：确认 `polynomial_values` 直接用 `(p : ℤ) ∣ f.eval (b + i)`，`quadratic_cover` 直接写出 `if p = 2 then 1 else if p % 4 = 1 then 2 else 0`，`quadratic_values` 直接用 `(p : ℤ) ∣ (b + i)^2 + 1`。
4. **指数括号优先级**：确认 Lean 4 中 `log (log k) ^ 2` 解析为 $(\log\log k)^2$（而非 $\log((\log k)^2)$）。
5. **数域范数等价与统一界（`norm_interval_iff`, `norm_identity`, `norm_modulus`, `norm_saving`）**：确认 `norm_modulus` 直接用 Mathlib 原生 `Algebra.norm ℤ` 与 `(Algebra.adjoin ℤ {α}).toSubmodule.toAddSubgroup.index`，且 `∃ c C` 仅依赖固定数域 `K`，在 `β, α, N, k, b` 之前选取。
6. **源码扫描与导出一致性**：扫描 `root_verify/src/` 与 `root_verify/joined/`，确认零 `sorry`、零自定义 `axiom`、零 `native_decide`（注：上游 `H2ANT/PrimeDistribution/TwistedPerron.lean` 注释中含普通英文动词 `admit`，非 tactic），并抽查 `proof.jsonl` 中目标类型与源码一致。

---

## 建议 Agent 输出的独立核验报告模板

1. **验证结论**（通过 / 存疑 / 失败，一句话定性）
2. **运行环境**（操作系统、CPU、Lean 精确版本、Python 版本、内核回放耗时）
3. **离线内核回放实测结果**（实测 SHA-256、定理数、公理表、`leanchecker` 原样输出与退出码）
4. **防作弊 6 项审查结果**（逐项打钩并引用文件与行号）
5. **论文与边界核对**（确认论文表述、常数非显式说明、以及第 6/7 节纸笔扩展边界均诚实准确）
