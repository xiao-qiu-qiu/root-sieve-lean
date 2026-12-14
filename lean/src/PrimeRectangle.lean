import PrimeRegion

open Real Filter
noncomputable section
namespace RootSieve.PrimeSeries.Model
open H2ANT.AnalyticTools.ComplexAnalysis

variable {b : ℕ → ℝ} (m : Model b)

private theorem local_bound {L η : ℝ} (high : 1 ≤ L) (bound : m.Bound L)
    (shift : exp (-L) ≤ η) (small : η ≤ m.radius / 4)
    (free : ∀ y : ℂ, 1-5*η ≤ y.re → y.re ≤ 2 → |y.im| ≤ exp (2*L) → m.G y ≠ 0)
    (z : ℂ) (left : 1-η ≤ z.re) (right : z.re ≤ 1.5) (im : |z.im| ≤ exp L) :
    DifferentiableAt ℂ (logDeriv m.G) z ∧ ‖logDeriv m.G z‖ ≤ 18*L/η := by
  let σ := max (1+η) z.re
  let c := atHeight σ z.im
  have ep := (exp_pos _).trans_le shift
  have thin : 4*η ≤ 1/4 := by linarith only [small, m.radius_small]
  have lo : 1+η ≤ σ := le_max_left _ _
  have hi : σ ≤ 1.5 := max_le (by linarith) right
  have top : σ ≤ 2 := by linarith
  have atZ : z ∈ Metric.closedBall c (2*η) := by
    have le : z.re ≤ σ := le_max_right _ _
    have near : σ ≤ z.re + 2*η := max_le (by linarith) (by linarith)
    rw [Metric.mem_closedBall, Complex.dist_of_im_eq (by simp [c]),
      show c.re = σ from realPart _ _, Real.dist_eq, abs_le]
    constructor <;> linarith
  have sub : Metric.ball c (4*η) ⊆ Metric.closedBall c m.radius :=
    Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by linarith))
  have regular := m.disc_analytic (t := z.im) (by linarith : 1 < σ) top
  have nz : ∀ y ∈ Metric.ball c (4*η), m.G y ≠ 0 := by
    intro y hy
    have dist : ‖y - c‖ ≤ 4*η := by rw [← dist_eq_norm]; exact le_of_lt hy
    have re := (Complex.abs_re_le_norm _).trans dist
    have ti := (Complex.abs_im_le_norm _).trans dist
    rw [Complex.sub_re, show c.re = σ from realPart _ _, abs_le] at re
    rw [Complex.sub_im, show c.im = z.im from imagPart _ _, abs_le] at ti
    apply free y (by linarith only [re, lo, ep]) (by linarith only [re, hi, thin])
    have large : 2 * exp L ≤ exp (2*L) := by
      rw [two_mul L, exp_add]
      exact mul_le_mul_of_nonneg_right (by linarith only [high, add_one_le_exp L]) (exp_pos _).le
    rw [abs_le] at im ⊢
    constructor <;> linarith only [ti, im, large, thin, add_one_le_exp L, high]
  have inside : z ∈ Metric.ball c (4*η) :=
    Metric.closedBall_subset_ball (by linarith only [ep] : 2*η < 4*η) atZ
  have az := regular z (sub inside)
  constructor
  · exact az.deriv.differentiableAt.div az.differentiableAt (nz z inside)
  have h := landau_logDeriv_le_of_ne_zero (by positivity : 0 ≤ 2*η)
    (by linarith : 2*η < 4*η) (regular.differentiableOn.mono sub) nz
    (fun y hy => bound σ z.im (by linarith) top (by linarith [exp_pos L]) y (sub hy)) atZ
  rw [log_exp] at h
  exact h.trans_eq (by field_simp; ring)

theorem rectangle :
    ∃ d D : ℝ, 0 < d ∧ d ≤ 1/8 ∧ 0 < D ∧ ∀ᶠ L : ℝ in atTop, ∀ z : ℂ,
      1 - d/L ≤ z.re → z.re ≤ 1.5 → |z.im| ≤ exp L →
      DifferentiableAt ℂ (logDeriv m.G) z ∧ ‖logDeriv m.G z‖ ≤ D * L^2 := by
  obtain ⟨w, wp, small, free⟩ := m.region
  let d := w/10
  have dp : 0 < d := by unfold d; positivity
  refine ⟨d, 18/d, dp, by unfold d; linarith, by positivity, ?_⟩
  have growth : Tendsto (fun L : ℝ => 2*L) atTop atTop :=
    tendsto_id.const_mul_atTop (by norm_num)
  filter_upwards [m.ratio_bound, growth.eventually free,
    scale dp (div_pos m.radius_pos (by norm_num : (0:ℝ) < 4))] with L bound nz hs z lo hi im
  obtain ⟨high, shift, size⟩ := hs
  rw [show w/(2*L) = 5*(d/L) by unfold d; ring] at nz
  rw [show 18/d*L^2 = 18*L/(d/L) by rw [div_div_eq_mul_div (18*L) d L]; ring]
  exact m.local_bound high bound shift size nz z lo hi im

end RootSieve.PrimeSeries.Model
