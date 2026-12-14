import PrimeZero

open Real Filter
open scoped Topology
noncomputable section
namespace RootSieve.PrimeSeries.Model

theorem scale {a b : ℝ} (ap : 0 < a) (bp : 0 < b) :
    ∀ᶠ L : ℝ in atTop, 1 ≤ L ∧ exp (-L) ≤ a/L ∧ a/L ≤ b := by
  have small : Tendsto (fun L : ℝ => a/L) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  filter_upwards [eventually_ge_atTop (1 : ℝ), (isLittleO_pow_exp_atTop (n := 1)).bound ap,
    small.eventually (ge_mem_nhds bp)] with L high h low
  have lp : 0 < L := by linarith
  refine ⟨high, ?_, low⟩
  rw [exp_neg, ← one_div, div_le_div_iff₀ (exp_pos _) lp, one_mul]
  simpa [Real.norm_eq_abs, abs_of_pos lp, abs_of_pos (exp_pos L)] using h

variable {b : ℕ → ℝ} (m : Model b)

theorem region :
    ∃ w : ℝ, 0 < w ∧ w ≤ 1/8 ∧ ∀ᶠ L : ℝ in atTop, ∀ z : ℂ,
      1-w/L ≤ z.re → z.re ≤ 2 → |z.im| ≤ exp L → m.G z ≠ 0 := by
  obtain ⟨r, rp, near⟩ := m.near_one
  let a := m.radius / 2000
  have ap : 0 < a := div_pos m.radius_pos (by norm_num)
  refine ⟨a/10, by positivity, ?_, ?_⟩
  · unfold a
    linarith only [m.radius_small]
  filter_upwards [m.ratio_bound, scale ap (lt_min (div_pos m.radius_pos
    (by norm_num : (0:ℝ) < 4)) (div_pos rp (by norm_num : (0:ℝ) < 100)))]
    with L bound hs z lower upper im
  obtain ⟨high, shift, size⟩ := hs
  obtain ⟨thin, narrow⟩ := le_min_iff.mp size
  rw [show a/10/L = a/L/10 by ring] at lower
  rcases lt_or_ge 1 z.re with h | h
  · exact m.nonzero h upper
  rcases lt_or_ge |z.im| (r/2) with small | away
  · apply near z
    rw [dist_eq_norm]
    apply (Complex.norm_le_abs_re_add_abs_im _).trans_lt
    rw [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, sub_zero,
      abs_of_nonpos (sub_nonpos.mpr h)]
    linarith only [small, lower, narrow, rp]
  have cost : a/L * L ≤ m.radius / 2000 :=
    (div_mul_cancel₀ a (by linarith : L ≠ 0)).le
  exact m.exclude rp bound shift thin narrow cost im h lower away

end RootSieve.PrimeSeries.Model
