import PrimeModel

open Filter
noncomputable section
namespace RootSieve.PrimeSeries.Model
open H2ANT.AnalyticTools.ComplexAnalysis

variable {b : ℕ → ℝ} (m : Model b)

def radius := m.δ / 4

theorem radius_pos : 0 < m.radius := div_pos m.positive (by norm_num)

theorem radius_small : m.radius ≤ 1 / 4 := div_le_div_of_nonneg_right m.small (by norm_num)

theorem disc_re {σ t : ℝ} {z : ℂ} (lo : 1 < σ) (hi : σ ≤ 2)
    (hz : z ∈ Metric.closedBall (atHeight σ t) m.radius) :
    1 - m.δ / 2 ≤ z.re ∧ z.re ≤ 3 := by
  have h := (Complex.abs_re_le_norm (z - atHeight σ t)).trans
    (show ‖z - atHeight σ t‖ ≤ m.radius by rw [← dist_eq_norm]; exact hz)
  rw [Complex.sub_re, realPart, abs_le] at h
  unfold radius at h
  constructor <;> linarith only [lo, hi, h, m.positive, m.small]

theorem disc_analytic {σ t : ℝ} (lo : 1 < σ) (hi : σ ≤ 2) :
    AnalyticOnNhd ℂ m.G (Metric.closedBall (atHeight σ t) m.radius) := by
  intro z hz
  exact m.analytic z (show 1 - m.δ < z.re by
    linarith only [m.positive, (m.disc_re lo hi hz).1])

def Bound (L : ℝ) : Prop :=
  ∀ σ t : ℝ, Real.exp (-L) ≤ σ - 1 → σ ≤ 2 → |t| ≤ 2 * Real.exp L →
    ∀ z ∈ Metric.closedBall (atHeight σ t) m.radius,
      ‖m.G z / m.G (atHeight σ t)‖ ≤ Real.exp (6*L)

theorem ratio_bound : ∀ᶠ L : ℝ in atTop, m.Bound L := by
  obtain ⟨D, dp, growth⟩ := m.growth
  obtain ⟨d, positive, low⟩ := m.lower
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_ge_atTop (36 * D / d)]
    with L high big σ t hσ s2 ht z hz
  have lp : 0 < L := by linarith
  have sp : 1 < σ := by linarith only [hσ, Real.exp_pos (-L)]
  have first : 1 < (atHeight σ t).re := by simpa
  have last : (atHeight σ t).re ≤ 2 := by simpa
  have pos := norm_pos_iff.mpr (m.nonzero first last)
  have base := low _ first last
  rw [realPart] at base
  have large := (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Real.exp_pos _).le hσ 2) positive.le).trans base
  have im : |z.im| + 3 ≤ 6 * Real.exp L := by
    have h := (Complex.abs_im_le_norm (z - atHeight σ t)).trans
      (show ‖z - atHeight σ t‖ ≤ m.radius by rw [← dist_eq_norm]; exact hz)
    rw [Complex.sub_im, imagPart, abs_le] at h
    rw [abs_le] at ht
    rw [← le_sub_iff_add_le, abs_le]
    constructor <;> linarith only [h, ht, m.radius_small, Real.one_le_exp_iff.mpr lp.le]
  obtain ⟨lower, upper⟩ := m.disc_re sp s2 hz
  rw [norm_div, div_le_iff₀ pos]
  refine (growth z lower upper).trans ((mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) im 2) dp.le).trans ?_)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left large (Real.exp_pos _).le)
  have wide : 36 * D ≤ d * Real.exp (2*L) := by
    rw [mul_comm d, ← div_le_iff₀ positive]
    linarith only [big, high, Real.add_one_le_exp (2*L)]
  calc
    _ = 36 * D * Real.exp L ^ 2 := by ring
    _ ≤ d * Real.exp (2*L) * Real.exp L ^ 2 :=
      mul_le_mul_of_nonneg_right wide (sq_nonneg _)
    _ = _ := by
      rw [mul_assoc, mul_left_comm (Real.exp (6*L)) d, ← Real.exp_nat_mul, ← Real.exp_nat_mul,
        ← Real.exp_add, ← Real.exp_add]
      push_cast
      ring_nf

end RootSieve.PrimeSeries.Model
