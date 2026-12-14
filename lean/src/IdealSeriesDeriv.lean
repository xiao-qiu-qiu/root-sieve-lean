import PrimeModel
import LandauSeriesModel
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.Injectivity

noncomputable section
namespace RootSieve.PrimeSeries
open Complex Filter LSeries

def primitiveCoeff (b : ℕ → ℝ) (n : ℕ) : ℝ := b n / Real.log n

variable {w b : ℕ → ℝ} {κ δ D : ℝ}

theorem primitive_nonneg (hb : ∀ n, 0 ≤ b n) (n : ℕ) : 0 ≤ primitiveCoeff b n :=
  div_nonneg (hb n) (Real.log_natCast_nonneg n)

private theorem log_bound (bound : ∀ n, b n ≤ D * ArithmeticFunction.vonMangoldt n) (n : ℕ) :
    b n ≤ |D| * Real.log n :=
  (bound n).trans (mul_le_mul (le_abs_self _) ArithmeticFunction.vonMangoldt_le_log
    ArithmeticFunction.vonMangoldt_nonneg (abs_nonneg D))

theorem primitive_abscissa (hb : ∀ n, 0 ≤ b n)
    (bound : ∀ n, b n ≤ D * ArithmeticFunction.vonMangoldt n) :
    abscissaOfAbsConv (coeff (primitiveCoeff b)) ≤ 1 := by
  apply abscissaOfAbsConv_le_of_le_const
  refine ⟨|D|,fun n _ => ?_⟩
  rw [coeff, Complex.norm_real, Real.norm_of_nonneg (primitive_nonneg hb n)]
  unfold primitiveCoeff
  rcases (Real.log_natCast_nonneg n).eq_or_lt with zero | pos
  · rw [← zero,div_zero]
    exact abs_nonneg _
  exact (div_le_iff₀ pos).mpr (log_bound bound n)

theorem log_primitive (hb : ∀ n, 0 ≤ b n)
    (bound : ∀ n, b n ≤ D * ArithmeticFunction.vonMangoldt n) :
    logMul (coeff (primitiveCoeff b)) = coeff b := by
  funext n
  have eq : Real.log n * primitiveCoeff b n = b n := by
    by_cases zero : Real.log n = 0
    · rw [zero,zero_mul]
      exact le_antisymm (hb n) (by simpa [zero] using log_bound bound n)
    exact mul_div_cancel₀ _ zero
  simp only [logMul, coeff, ← Complex.natCast_log, ← Complex.ofReal_mul, eq]

theorem series_abscissa (cont : Landau.Continuation w κ δ) :
    abscissaOfAbsConv (coeff w) ≤ 1 := by
  have h := abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable (f := coeff w) (x := 1)
    (fun _ hs => cont.summable hs)
  simpa using h

theorem b_summable (hb : ∀ n, 0 ≤ b n)
    (bound : ∀ n, b n ≤ D * ArithmeticFunction.vonMangoldt n) {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (coeff b) s := by
  rw [← log_primitive hb bound]
  exact LSeriesSummable_logMul_of_lt_re
    ((primitive_abscissa hb bound).trans_lt (by exact_mod_cast hs))

theorem series_deriv (cont : Landau.Continuation w κ δ)
    (hb : ∀ n, 0 ≤ b n) (bound : ∀ n, b n ≤ D * ArithmeticFunction.vonMangoldt n)
    (conv : ∀ n : ℕ, (∑ d ∈ n.divisorsAntidiagonal, w d.1 * b d.2) = w n * Real.log n)
    {s : ℂ} (hs : 1 < s.re) :
    HasDerivAt (LSeries (coeff w)) (-(LSeries (coeff w) s * LSeries (coeff b) s)) s := by
  have eq : logMul (coeff w) = convolution (coeff w) (coeff b) := by
    funext n
    rw [convolution_def]
    simp only [logMul,coeff,← Complex.natCast_log,← Complex.ofReal_mul,← Complex.ofReal_sum,
      conv, mul_comm (Real.log _)]
  have result := LSeries_hasDerivAt (s := s) ((series_abscissa cont).trans_lt
    (by exact_mod_cast hs))
  rw [eq,LSeries_convolution' (show LSeriesSummable (coeff w) s from cont.summable hs)
    (b_summable hb bound hs)] at result
  exact result

end RootSieve.PrimeSeries
