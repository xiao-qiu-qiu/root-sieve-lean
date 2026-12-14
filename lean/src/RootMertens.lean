import Mathlib.NumberTheory.AbelSummation
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

namespace RootSieve
open Filter Finset MeasureTheory Real

private theorem mertens_deriv {t : ℝ} (ht : 1 < t) :
    HasDerivAt (fun u : ℝ => (u * log u)⁻¹) (-(log t + 1) / (t * log t) ^ 2) t := by
  have ht0 := (zero_lt_one.trans ht).ne'
  have d : HasDerivAt (fun u : ℝ => (u * log u)⁻¹)
      (-(1 * log t + t * t⁻¹) / (t * log t) ^ 2) t :=
    ((hasDerivAt_id t).mul (Real.hasDerivAt_log ht0)).inv (mul_ne_zero ht0 (log_pos ht).ne')
  simpa only [one_mul, mul_inv_cancel₀ ht0] using d

/-- Above log t = 4, the second term of the Abel kernel absorbs the Q1 error. -/
private theorem mertens_kernel {t s : ℝ} (ht : 1 < t) (hl : 4 ≤ log t)
    (hs : |s - t| ≤ 3 * t / log t ^ (2 : ℝ)) :
    t⁻¹ / log t ≤ -(deriv (fun u : ℝ => (u * log u)⁻¹) t * s) := by
  have ht0 := zero_lt_one.trans ht
  have hl0 := log_pos ht
  rw [rpow_two] at hs
  have below : t - 3 * t / log t ^ 2 ≤ s := by linarith [(abs_le.mp hs).1]
  rw [(mertens_deriv ht).deriv, neg_div, neg_mul, neg_neg]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left below (by positivity :
    0 ≤ (log t + 1) / (t * log t) ^ 2))
  field_simp
  nlinarith [sq_nonneg (log t - 4)]

theorem root_mertens (ν : ℕ → ℝ) (hν : ∀ p : ℕ, 0 ≤ ν p)
    (h : ∀ᶠ x : ℝ in atTop, |(∑ p ∈ Nat.primesLE ⌊x⌋₊, ν p * log p) - x| ≤
      3 * x / log x ^ (2 : ℝ)) :
    ∃ K : ℝ, ∀ᶠ x : ℝ in atTop, log (log x) - K ≤ ∑ p ∈ Nat.primesLE ⌊x⌋₊, ν p / p := by
  let c (p : ℕ) := if p.Prime then ν p * log p else 0
  let f (t : ℝ) := (t * log t)⁻¹
  have cumulative (t : ℝ) : (∑ p ∈ Icc 0 ⌊t⌋₊, c p) = ∑ p ∈ Nat.primesLE ⌊t⌋₊, ν p * log p := by
    rw [Nat.primesLE_eq_filter_range, Nat.range_succ_eq_Icc_zero, sum_filter]
  obtain ⟨a, ha⟩ := eventually_atTop.mp ((h.and (eventually_gt_atTop (1 : ℝ))).and
    (tendsto_log_atTop.eventually_ge_atTop 4))
  have ha1 := (ha a le_rfl).1.2
  have ha0 := zero_le_one.trans ha1.le
  refine ⟨log (log a) + f a * ∑ p ∈ Icc 0 ⌊a⌋₊, c p, ?_⟩
  filter_upwards [eventually_ge_atTop a] with x hx
  have dh : IntegrableOn (deriv f) (Set.Icc a x) := by
    apply ContinuousOn.integrableOn_Icc
    refine ContinuousOn.congr (f := fun t => -(log t + 1) / (t * log t) ^ 2) ?_
      (fun t ht => (mertens_deriv (ha1.trans_le ht.1)).deriv)
    intro t ht
    have hpos := ha1.trans_le ht.1
    have ht0 := (zero_lt_one.trans hpos).ne'
    have htl := (log_pos hpos).ne'
    have hden := pow_ne_zero 2 (mul_ne_zero ht0 htl)
    apply ContinuousAt.continuousWithinAt
    fun_prop
  have abel := sum_mul_eq_sub_sub_integral_mul c (f := f) ha0 hx
    (fun _ ht => (mertens_deriv (ha1.trans_le ht.1)).differentiableAt) dh
  rw [← intervalIntegral.integral_of_le hx] at abel
  have main : log (log x) - log (log a) ≤
      -(∫ t in a..x, deriv f t * ∑ p ∈ Icc 0 ⌊t⌋₊, c p) := by
    rw [← integral_inv_div_log ha1 (ha1.trans_le hx), ← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_mono_on hx
    · apply ContinuousOn.intervalIntegrable
      rw [Set.uIcc_of_le hx]
      intro t ht
      have hpos := ha1.trans_le ht.1
      have ht0 := (zero_lt_one.trans hpos).ne'
      have htl := (log_pos hpos).ne'
      apply ContinuousAt.continuousWithinAt
      fun_prop
    · rw [intervalIntegrable_iff_integrableOn_Icc_of_le hx]
      exact (integrableOn_mul_sum_Icc c (m := 0) ha0 dh).neg
    · intro t ht
      obtain ⟨⟨hs, ht1⟩, hl⟩ := ha t ht.1
      rw [cumulative]
      exact mertens_kernel ht1 hl hs
  have boundary : 0 ≤ f x * ∑ p ∈ Icc 0 ⌊x⌋₊, c p := by
    rw [cumulative]
    have hx1 := ha1.trans_le hx
    exact mul_nonneg (inv_nonneg.mpr (mul_nonneg (ha0.trans hx) (log_pos hx1).le))
      (sum_nonneg fun p _ => mul_nonneg (hν p) (log_natCast_nonneg p))
  calc
    _ ≤ ∑ p ∈ Ioc ⌊a⌋₊ ⌊x⌋₊, f p * c p := by linarith only [main, boundary, abel]
    _ = ∑ p ∈ Ioc ⌊a⌋₊ ⌊x⌋₊ with p.Prime, ν p / p := by
      rw [sum_filter]
      apply sum_congr rfl
      intro p _
      by_cases hp : p.Prime
      · have h1 : 1 < (p : ℝ) := by exact_mod_cast hp.one_lt
        have hlog := (log_pos h1).ne'
        simp only [c, hp, ite_true, f]
        field_simp
      · simp [c, hp]
    _ ≤ _ := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro p hp
        exact Nat.mem_primesLE.mpr ⟨(mem_Ioc.mp (mem_filter.mp hp).1).2, (mem_filter.mp hp).2⟩
      · exact fun p _ _ => div_nonneg (hν p) (Nat.cast_nonneg _)

end RootSieve
