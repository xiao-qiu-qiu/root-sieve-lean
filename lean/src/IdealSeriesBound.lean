import IdealSeriesExp

namespace RootSieve.PrimeSeries
open Complex Filter LSeries

variable {w b : ℕ → ℝ} {κ δ D : ℝ}

private theorem compare_term (hb : ∀ n, 0 ≤ b n) (s : ℂ) (n : ℕ) :
    0 ≤ (term (coeff b) s n).re + (term (coeff b) s.re n).re := by
  have norm : ‖term (coeff b) s n‖ = (term (coeff b) s.re n).re := by
    rw [norm_term_eq]
    by_cases hn : n = 0
    · simp [hn]
    rw [ite_eq_right hn,term_of_ne_zero hn,coeff,Complex.norm_real,Real.norm_of_nonneg (hb n),
      ← Complex.ofReal_natCast, ← Complex.ofReal_cpow (Nat.cast_nonneg n),
      ← Complex.ofReal_div, Complex.ofReal_re]
  rw [← norm]
  linarith only [neg_le_of_abs_le (Complex.abs_re_le_norm (term (coeff b) s n))]

theorem series_product (cont : Landau.Continuation w κ δ) (one : w 1 = 1)
    (hb : ∀ n, 0 ≤ b n) (bound : ∀ n, b n ≤ D * ArithmeticFunction.vonMangoldt n)
    (conv : ∀ n : ℕ, (∑ d ∈ n.divisorsAntidiagonal, w d.1 * b d.2) = w n * Real.log n)
    {s : ℂ} (hs : 1 < s.re) :
    1 ≤ ‖LSeries (coeff w) s‖ * ‖LSeries (coeff w) s.re‖ := by
  let f := coeff (primitiveCoeff b)
  have sum (z : ℂ) (hz : 1 < z.re) :
      HasSum (fun n => (term f z n).re) (LSeries f z).re :=
    Complex.reCLM.hasSum (LSeriesSummable_of_abscissaOfAbsConv_lt_re
      (s := z) ((primitive_abscissa hb bound).trans_lt (by exact_mod_cast hz))).hasSum
  rw [series_exp cont one hb bound conv hs, series_exp cont one hb bound conv (s := s.re) hs,
    Complex.norm_exp, Complex.norm_exp, ← Real.exp_add, Real.one_le_exp_iff,
    ← ((sum s hs).add (sum s.re hs)).tsum_eq]
  exact tsum_nonneg (compare_term (primitive_nonneg hb) s)

theorem series_lower (cont : Landau.Continuation w κ δ) (hδ : 0 < δ) (one : w 1 = 1)
    (hb : ∀ n, 0 ≤ b n) (bound : ∀ n, b n ≤ D * ArithmeticFunction.vonMangoldt n)
    (conv : ∀ n : ℕ, (∑ d ∈ n.divisorsAntidiagonal, w d.1 * b d.2) = w n * Real.log n) :
    ∃ d : ℝ, 0 < d ∧ ∀ s : ℂ, 1 < s.re → s.re ≤ 2 →
      d * (s.re - 1)^2 ≤ ‖cont.G s‖ := by
  obtain ⟨C,cp,grow⟩ := cont.growth
  refine ⟨(9*C)⁻¹,by positivity,?_⟩
  intro s hs top
  have lower (z : ℂ) (hz : 1 < z.re) :
      (z.re - 1) * ‖LSeries (coeff w) z‖ ≤ ‖cont.G z‖ := by
    rw [cont.eq hz, norm_mul]
    exact mul_le_mul_of_nonneg_right (by simpa using re_le_norm (z - 1)) (norm_nonneg _)
  have high : ‖cont.G s.re‖ ≤ 9*C := by
    have h := grow s.re (by simp only [ofReal_re]; linarith) (by simp only [ofReal_re]; linarith)
    simpa only [ofReal_im,abs_zero,zero_add,show (3:ℝ)^2 = 9 by norm_num,mul_comm C] using h
  rw [← div_eq_inv_mul, div_le_iff₀ (by positivity)]
  calc
    _ ≤ (s.re - 1)^2 * (‖LSeries (coeff w) s‖ * ‖LSeries (coeff w) s.re‖) :=
      le_mul_of_one_le_right (sq_nonneg _) (series_product cont one hb bound conv hs)
    _ = ((s.re - 1) * ‖LSeries (coeff w) s‖) * ((s.re - 1) * ‖LSeries (coeff w) s.re‖) := by ring
    _ ≤ _ := mul_le_mul (lower _ hs) ((lower s.re hs).trans high)
      (mul_nonneg (sub_nonneg.mpr hs.le) (norm_nonneg _)) (norm_nonneg _)

end RootSieve.PrimeSeries
