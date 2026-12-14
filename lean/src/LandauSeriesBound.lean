import LandauSeriesMellin

namespace RootSieve.Landau
open Finset Filter MeasureTheory
noncomputable section

variable {w : ℕ → ℝ} {κ δ C : ℝ} {s : ℂ}

private theorem majorant (hc : 0 < C) (err : ErrorBound w κ δ C)
    (hs : 1 - δ/2 ≤ s.re) :
    ∀ᵐ x : ℝ ∂volume.restrict (Set.Ioi 1),
      ‖residual w κ x * (x : ℂ) ^ (-(s+1))‖ ≤ C*x^(-1-δ/2) := by
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have one : 1 < x := hx
  have pos := zero_lt_one.trans one
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos pos, Complex.neg_re, Complex.add_re,
    Complex.one_re]
  refine (mul_le_mul_of_nonneg_right (residual_norm err one.le) (by positivity)).trans ?_
  rw [mul_assoc, ← Real.rpow_add pos]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le one.le (by linarith)) hc.le

theorem remainder_bound (hδ : 0 < δ) (hc : 0 < C) (err : ErrorBound w κ δ C)
    (hs : 1 - δ/2 ≤ s.re) : ‖remainder w κ s‖ ≤ 2*C/δ := by
  have lt : -1 - δ/2 < -1 := by linarith
  rw [remainder_eq]
  refine (norm_integral_le_of_norm_le
    ((integrableOn_Ioi_rpow_of_lt lt zero_lt_one).const_mul C) (majorant hc err hs)).trans_eq ?_
  rw [integral_const_mul, integral_Ioi_rpow_of_lt lt zero_lt_one, Real.one_rpow]
  rw [show -1 - δ/2 + 1 = -(δ/2) by ring]
  field_simp

private theorem residual_integrable (hw : ∀ n, 0 ≤ w n) (hδ : 0 < δ) (hc : 0 < C)
    (err : ErrorBound w κ δ C) (hs : 1 < s.re) :
    IntegrableOn (fun x : ℝ => residual w κ x * (x : ℂ) ^ (-(s+1))) (Set.Ioi 1) := by
  have lt : -1 - δ/2 < -1 := by linarith
  refine ((integrableOn_Ioi_rpow_of_lt lt zero_lt_one).const_mul C).mono' ?_
    (majorant hc err (by linarith : 1 - δ/2 ≤ s.re))
  have pow := integrableOn_Ioi_cpow_of_lt
    (a := -(s+1)) (by simp only [Complex.neg_re, Complex.add_re, Complex.one_re]; linarith)
    zero_lt_one
  exact (residual_measurable hw κ).aestronglyMeasurable.mul pow.aestronglyMeasurable

private theorem integrand_split (w : ℕ → ℝ) (κ : ℝ) (s : ℂ) {x : ℝ} (hx : 1 < x) :
    (∑ n ∈ Icc 1 ⌊x⌋₊, (w n : ℂ)) * (x : ℂ)^(-(s+1)) =
      residual w κ x * (x : ℂ)^(-(s+1)) + κ * (x : ℂ)^(-s) := by
  have pos : 0 < x := zero_lt_one.trans hx
  have eq : (x : ℂ) ^ (-s) = (x : ℂ) ^ (-(s+1)) * x := by
    rw [show -s = -(s+1) + 1 by ring, Complex.cpow_add (-(s+1)) 1
      (by exact_mod_cast pos.ne' : (x : ℂ) ≠ 0), Complex.cpow_one]
  rw [eq, residual, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_sum]
  ring

theorem series_eq (hw : ∀ n, 0 ≤ w n) (hδ : 0 < δ) (hc : 0 < C)
    (err : ErrorBound w κ δ C) (hs : 1 < s.re) :
    LSeries (fun n => (w n : ℂ)) s = s * (remainder w κ s + κ / (s-1)) := by
  have lt : (-s).re < -1 := by rw [Complex.neg_re]; linarith
  have main : (∫ x in Set.Ioi (1 : ℝ), (κ : ℂ) * (x : ℂ)^(-s)) = κ / (s-1) := by
    rw [integral_const_mul, integral_Ioi_cpow_of_lt lt zero_lt_one, Complex.ofReal_one,
      Complex.one_cpow, show -s + 1 = -(s-1) by ring, neg_div_neg_eq, mul_one_div]
  rw [LSeries_eq_mul_integral_of_nonneg w zero_le_one hs (partial_bigO hw hδ hc err) hw,
    remainder_eq, ← main,
    ← integral_add (residual_integrable hw hδ hc err hs)
      ((integrableOn_Ioi_cpow_of_lt lt zero_lt_one).const_mul (κ : ℂ))]
  apply congrArg (s * ·)
  apply setIntegral_congr_fun measurableSet_Ioi
  exact fun _ hx => integrand_split w κ s hx

end
end RootSieve.Landau
