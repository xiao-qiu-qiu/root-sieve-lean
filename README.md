# Upper Bounds for Gaps in Polynomial Root Sieves (Lean 4)

[![Lean 4.36.0](https://img.shields.io/badge/Lean-4.36.0-blue.svg)](https://github.com/leanprover/lean4/releases/tag/v4.36.0)
[![Axioms](https://img.shields.io/badge/Axioms-propext%20%7C%20Classical.choice%20%7C%20Quot.sound-brightgreen.svg)](#verification-summary)
[![License](https://img.shields.io/badge/License-Apache--2.0-lightgrey.svg)](LICENSE)

> [中文说明 (README_zh.md)](README_zh.md) · [English Paper PDF (19 pages)](paper/root_sieve_paper.pdf) · [中文论文 PDF (10 pages)](paper/root_sieve_paper_zh.pdf) · [Verification Guide](verify/AGENT_VERIFY_GUIDE.md)

An unconditional **Lean 4.36.0** formalization and self-contained manuscript establishing a **superlogarithmic saving** $O_f\!\big(k^2 \exp(-c_f(\log\log k)^2)\big)$ for gaps in **polynomial root sieves** (arbitrary residue tables bounded by the local root counts $\nu_f(p)$), the explicit quadratic case $T^2 + 1$, and **uniform norm-polynomial covering bounds in fixed number fields**.

This is the companion polynomial and number-field generalization of [`jacobsthal-superlogarithmic-lean`](https://github.com/xiao-qiu-qiu/jacobsthal-superlogarithmic-lean).

---

## Main Results

Let $f \in \mathbb{Z}[T]$ be irreducible over $\mathbb{Q}$ of degree $d \ge 2$ with no fixed prime divisor, and let $\nu_f(p) = \#\{x \in \mathbb{F}_p : f(x) = 0\}$.

1. **General Irreducible Polynomials (Corollary 2 / `polynomial_cover`, `polynomial_saving`, `polynomial_values`):** There exist $c_f, C_f > 0$ depending only on $f$ such that for every $k \ge 3$, every choice of at most $k$ distinct primes $P$, every choice of arbitrary forbidden residue sets $R_p \subset \mathbb{Z}/p\mathbb{Z}$ with $|R_p| \le \nu_f(p)$, and every integer starting point $b \in \mathbb{Z}$, any completely covered block of $m$ consecutive integers satisfies
   $$m \le C_f k^2 \exp\!\big(-c_f(\log\log k)^2\big).$$
   In particular, for every $N$ with $\omega(N) \le k$, every interval of length $> C_f k^2 \exp(-c_f(\log\log k)^2)$ contains an integer $n$ with $\gcd(f(n), N) = 1$.
2. **Quadratic Specialization $T^2 + 1$ (`quadratic_cover`, `quadratic_values`, `quadratic_saving`):** The same bound holds explicitly with capacity $1$ at $p = 2$, $2$ at $p \equiv 1 \pmod 4$, and $0$ at $p \equiv 3 \pmod 4$ (and hence uniformly for $n^2 + b^2$ whenever $\gcd(b, N) = 1$).
3. **Fixed Number Field Norm Identity & Uniform Bound (Proposition 5 / `norm_interval_iff`, `norm_identity`, `norm_modulus`, `norm_saving`):** For any fixed number field $K$ of degree $d \ge 2$, the arbitrary-table extremal covering problem equals the supremum over all integral generators $\alpha \in \mathcal{O}_K$ and moduli $N$ ($\omega(N) \le k$, all $p \mid N$ with $p > d$ and $p \nmid [\mathcal{O}_K : \mathbb{Z}[\alpha]]$) of the maximum block covered by $\gcd(|N_{K/\mathbb{Q}}(n - \alpha)|, N) > 1$, yielding a single pair of constants $(c_K, C_K)$ independent of the height or discriminant of $\alpha$.

---

## Formal Statements (Directly Expanded in Standard Mathlib Primitives)

In [`lean/src/PolynomialSaving.lean`](lean/src/PolynomialSaving.lean), `RootSieve.polynomial_cover` expands every hypothesis directly using `Set.ncard`, `ZMod`, `Polynomial.eval`, and `Real.exp`/`Real.log`:

```lean
theorem polynomial_cover (f : ℤ[X]) (irr : Irreducible (f.map (Int.castRingHom ℚ)))
    (deg : 2 ≤ f.natDegree) (hf : ∀ p : ℕ, p.Prime → ∃ n : ℤ, ¬ (p : ℤ) ∣ f.eval n) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ k : ℕ, 3 ≤ k → ∀ m : ℕ, ∀ P : Finset ℕ,
      ∀ R : (p : ℕ) → Finset (ZMod p), ∀ b : ℤ, P.card ≤ k →
      (∀ p ∈ P, p.Prime ∧ (R p).card ≤
        Set.ncard {x : ZMod p | (f.map (Int.castRingHom (ZMod p))).eval x = 0}) →
      (∀ i : ℕ, i < m → ∃ p ∈ P, ((b + (i : ℤ) : ℤ) : ZMod p) ∈ R p) →
      (m : ℝ) ≤ C * k ^ 2 * exp (-c * log (log k) ^ 2)
```

Key exported declarations in `RootSieve`:
- `polynomial_saving` (simultaneously proves `IsGreatest (lengths f k) (H f k)` and the upper bound), `polynomial_cover`, `polynomial_values` ([`lean/src/PolynomialSaving.lean`](lean/src/PolynomialSaving.lean))
- `quadratic_saving`, `quadratic_cover`, `quadratic_values` ([`lean/src/RootSaving.lean`](lean/src/RootSaving.lean))
- `norm_interval_iff`, `norm_modulus` ([`lean/src/NormIdentity.lean`](lean/src/NormIdentity.lean)) and `norm_identity`, `norm_saving` ([`lean/src/NormMaximum.lean`](lean/src/NormMaximum.lean))
- 49-item audit entrypoint: [`lean/src/FinalAudit.lean`](lean/src/FinalAudit.lean)

---

## Offline Kernel Replay (Zero Mathlib / Lake Needed)

Download **`root-sieve-lean-4.36.0.zip`** (147 MB — contains `proof.jsonl`, all 500+ source inputs, `InspectExport.py`, and audit logs) from the **GitHub Release (`v1.0.0`)** assets, unzip it to a clean directory, and run with official **Lean 4.36.0** and Python 3:

```bash
python InspectExport.py proof.jsonl --replay --checker /path/to/lean-4.36.0/bin/leanchecker
```

*(On Windows use `leanchecker.exe`; if `leanchecker` is already on `PATH`, omit `--checker ...`.)*

Expected verified output (exit code `0`):
- `SHA256 5e8048d2f79c6c609b8553debe14a0a2d2591de6ffa831dbabfcdf8ea0b0e70f`
- `74011 theorem entries including ... RootSieve.polynomial_saving, RootSieve.polynomial_cover, RootSieve.polynomial_values, RootSieve.quadratic_saving, RootSieve.quadratic_cover, RootSieve.quadratic_values, ... RootSieve.norm_interval_iff, RootSieve.norm_identity, RootSieve.norm_modulus, RootSieve.norm_saving`
- `Axioms Classical.choice, Quot.sound, propext`
- `Lean default kernel accepts the solution`

See [`verify/AGENT_VERIFY_GUIDE.md`](verify/AGENT_VERIFY_GUIDE.md) for the complete 5-stage anti-cheating verification checklist.

---

## Verification Summary

- **Self-contained Prime Ideal Theorem**: Proved directly in Lean (`Landau.lean` through `PrimeIdeals.lean`, without external Chebotarev assumptions) and applied to both single-root and splitting fields.
- **Cache-free rebuild**: 488 total inputs (63 external dependency files + 425 companion/local modules compiled in 20 batches with `-DwarningAsError=true`), zero `sorry`, zero custom axioms.
- **Transitive axioms**: Strictly `propext`, `Classical.choice`, and `Quot.sound` across all 49 audited declarations and all 74,011 exported theorem entries.
- **Empty-environment replay**: Passed `leanchecker --from-export` in a clean temporary directory with `LEAN_PATH` and `LEAN_SRC_PATH` unset (`exit 0`).

---

## Scope and Honest Boundaries

1. **Existential constants**: Constants $c_f, C_f > 0$ (and $c_K, C_K > 0$) are existential and non-explicit, depending on the fixed polynomial $f$ (or fixed number field $K$) via the zero-free neighborhood of $\zeta_K(s)$ near $s = 1$.
2. **Lean scope vs. paper extensions**: Lean formalizes all core polynomial results (`polynomial_*`, `quadratic_*`) and Section 8 number-field norm theorems (`norm_*`) with empty exceptional set $E = \varnothing$. The Section 6 zero-relative-density abstract example and Section 7 arbitrary exceptional-set theorem (Theorem 3 / N3–N4) are paper-checked extensions.
3. **Not a replacement for unrestricted ideal covering**: Removing the subring-index condition $(N, [\mathcal{O}_K : \mathbb{Z}[\alpha]]) = 1$ raises the average local multiplicity above $1$ (e.g., $3/2$ for $\mathbb{Q}(i)$), exiting the dimension-one regime.
4. **Peer review**: Lean kernel checking guarantees formal logical validity from the three standard axioms; external mathematical peer review and priority checks remain open and welcome.

---

## AI Contribution Statement & Acknowledgements

> This work was conducted through human–AI collaboration. The core mathematical proof, including its exploration, derivation, refinement, and formalization in Lean 4, was developed **primarily by AI systems** (GPT-6.3-Astra via Dots and Codex). **Gemini 4 Neon** (via Antigravity) assisted with independent top-level statement/axiom auditing, verification-kit packaging, manuscript editing, the Chinese edition, and repository organization. The human author was responsible for problem selection, research direction, workflow orchestration, coordination of independent verification, academic integrity review, and manuscript preparation, and assumes responsibility for the published results.

**Upstream & Community Acknowledgements:**
- **Lean 4.36.0** and **Mathlib** (commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`).
- **[Goldbach proof repository](https://github.com/CGandGameEngineLearner/goldbach-proofs)** (commit `db8f5430ed530c5e27ef5c3cd4e66cd443203cff`), **`lixiang90`**'s [`AnalyticNumberTheory-Lean`](https://github.com/lixiang90/AnalyticNumberTheory-Lean), and our companion [`jacobsthal-superlogarithmic-lean`](https://github.com/xiao-qiu-qiu/jacobsthal-superlogarithmic-lean) sieve/grid modules.
