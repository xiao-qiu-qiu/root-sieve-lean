import PrimeTrig

open Complex Filter
open scoped Topology
noncomputable section
namespace RootSieve.PrimeSeries

/-- Analytic properties of the pole-removed function G(s) = (s - 1) Z(s).
The coefficients b are those of the negative logarithmic derivative of Z. -/
structure Model (b : ℕ → ℝ) where
  G : ℂ → ℂ
  δ : ℝ
  positive : 0 < δ
  small : δ ≤ 1
  analytic : AnalyticOnNhd ℂ G {s : ℂ | 1 - δ < s.re}
  one : G 1 ≠ 0
  growth : ∃ D : ℝ, 0 < D ∧ ∀ s : ℂ, 1 - δ/2 ≤ s.re → s.re ≤ 3 →
    ‖G s‖ ≤ D * (|s.im| + 3)^2
  lower : ∃ d : ℝ, 0 < d ∧ ∀ s : ℂ, 1 < s.re → s.re ≤ 2 →
    d * (s.re - 1)^2 ≤ ‖G s‖
  nonneg : ∀ n, 0 ≤ b n
  summable : ∀ {s : ℂ}, 1 < s.re → LSeriesSummable (coeff b) s
  right : ∀ {s : ℂ}, 1 < s.re → s.re ≤ 2 →
    logDeriv G s = (s - 1)⁻¹ - LSeries (coeff b) s

namespace Model
variable {b : ℕ → ℝ} (m : Model b)

theorem nonzero {s : ℂ} (h : 1 < s.re) (top : s.re ≤ 2) : m.G s ≠ 0 := by
  obtain ⟨d, dp, low⟩ := m.lower
  exact norm_pos_iff.mp ((mul_pos dp (sq_pos_of_pos (sub_pos.mpr h))).trans_le (low s h top))

theorem near_one : ∃ r : ℝ, 0 < r ∧ ∀ z : ℂ, dist z 1 < r → m.G z ≠ 0 := by
  have one : (1 : ℂ) ∈ {s : ℂ | 1 - m.δ < s.re} := by
    simp only [Set.mem_ofPred_eq, one_re]
    linarith only [m.positive]
  exact Metric.eventually_nhds_iff.mp ((m.analytic 1 one).continuousAt.eventually_ne m.one)

def pole (σ t : ℝ) := ((atHeight σ t - 1)⁻¹).re

theorem pole_zero {σ : ℝ} : pole σ 0 = 1 / (σ - 1) := by
  rw [pole, height_zero, ← Complex.ofReal_one, ← Complex.ofReal_sub,
    ← Complex.ofReal_inv, Complex.ofReal_re, one_div]

theorem pole_le {σ t r : ℝ} (rp : 0 < r) (ht : r ≤ |t|) : pole σ t ≤ 1/r := by
  refine (Complex.re_le_norm _).trans ?_
  rw [norm_inv, ← one_div]
  exact one_div_le_one_div_of_le rp (ht.trans (by
    simpa using Complex.abs_im_le_norm (atHeight σ t - 1)))

theorem positivity {σ : ℝ} (h : 1 < σ) (top : σ ≤ 2) (t : ℝ) :
    0 ≤ 3 * (1 / (σ - 1) - (logDeriv m.G (atHeight σ 0)).re) +
      4 * (pole σ t - (logDeriv m.G (atHeight σ t)).re) +
      (pole σ (2*t) - (logDeriv m.G (atHeight σ (2*t))).re) := by
  have eq (y : ℝ) :
      (LSeries (coeff b) (atHeight σ y)).re = pole σ y - (logDeriv m.G (atHeight σ y)).re := by
    rw [m.right (by simpa) (by simpa), Complex.sub_re, pole, sub_sub_cancel]
  have le := three_four_one m.nonneg m.summable h t
  rw [← height_zero σ, eq 0, eq t, eq (2*t), pole_zero] at le
  exact le

end Model
end RootSieve.PrimeSeries
