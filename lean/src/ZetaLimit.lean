import Mathlib.NumberTheory.EulerProduct.DirichletLSeries

namespace RootSieve
open Filter Real
open scoped Topology

theorem zeta_limit : ∃ Z : ℝ → ℝ,
    (∀ s : ℝ, 0 < s → Tendsto (fun N : ℕ => ∏ p ∈ Nat.primesBelow N,
      (1 - exp (-s * log p) / (p : ℝ))⁻¹) atTop (𝓝 (Z s))) ∧
    Tendsto (fun s : ℝ => s * Z s) (𝓝[>] 0) (𝓝 1) := by
  refine ⟨fun s => (riemannZeta ((s : ℂ) + 1)).re, ?_, ?_⟩
  · intro s hs
    have hr : 1 < ((s : ℂ) + 1).re := by simpa using hs
    have hz := Complex.continuous_re.continuousAt.tendsto.comp (riemannZeta_eulerProduct hr)
    apply hz.congr'
    filter_upwards with N
    have eq : (∏ p ∈ Nat.primesBelow N, (1 - (p : ℂ) ^ (-((s : ℂ) + 1)))⁻¹) =
        ((∏ p ∈ Nat.primesBelow N, (1 - exp (-s * log p) / (p : ℝ))⁻¹ : ℝ) : ℂ) := by
      rw [Complex.ofReal_prod]
      refine Finset.prod_congr rfl fun p hp => ?_
      have hpos := (Nat.prime_of_mem_primesBelow hp).pos
      have hn : (p : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
      rw [show -((s : ℂ) + 1) = -(s : ℂ) - 1 by ring, Complex.cpow_sub _ _ hn,
        Complex.cpow_one, Complex.cpow_def_of_ne_zero hn, Complex.ofReal_inv,
        Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_div, Complex.ofReal_exp,
        Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_log (Nat.cast_nonneg p),
        Complex.ofReal_natCast, mul_comm]
    exact (congrArg Complex.re eq).trans (Complex.ofReal_re _)
  · have shift : Tendsto (fun s : ℝ => (s : ℂ) + 1) (𝓝[>] 0) (𝓝[≠] 1) := by
      apply tendsto_nhdsWithin_iff.mpr
      constructor
      · have h := Complex.continuous_ofReal.continuousWithinAt
          (x := (0 : ℝ)) (s := Set.Ioi 0)
        simpa using h.tendsto.add_const (1 : ℂ)
      · filter_upwards [self_mem_nhdsWithin] with s hs
        have hpos : 0 < s := hs
        simpa using hpos.ne'
    have hz := Complex.continuous_re.continuousAt.tendsto.comp (riemannZeta_residue_one.comp shift)
    simpa [Function.comp_def, Complex.mul_re] using hz

end RootSieve
