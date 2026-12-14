import PrimeRectangle
import PrimePerronModel

open Real Filter
namespace RootSieve.PrimeSeries

/-- Subtracting two logarithmic derivatives eliminates the common pole. -/
theorem difference {a b : ℕ → ℝ} (ma : Model a) (mb : Model b) {N : ℝ} (np : 0 < N) :
    PerronInput (fun n => (a n - b n) / N) := by
  refine ⟨fun s => (logDeriv mb.G s - logDeriv ma.G s) / (N : ℂ), ?_, ?_⟩
  · intro s hs top
    have eq : coeff (fun n => (a n - b n) / N) =
        (N : ℂ)⁻¹ • (coeff a - coeff b) := by
      ext n : 1
      simp [coeff, div_eq_inv_mul]
    dsimp only
    rw [eq, LSeries_smul, LSeries_sub (ma.summable hs) (mb.summable hs),
      ma.right hs top, mb.right hs top]
    ring
  obtain ⟨u, U, up, us, Upos, ua⟩ := ma.rectangle
  obtain ⟨v, V, vp, _, Vpos, vb⟩ := mb.rectangle
  refine ⟨min u v, (V+U)/N, lt_min up vp, (min_le_left _ _).trans us, by positivity, ?_⟩
  filter_upwards [ua, vb, eventually_gt_atTop (0 : ℝ)] with L ha hb lp z left right im
  obtain ⟨da, ba⟩ := ha z ((sub_le_sub_left
    (div_le_div_of_nonneg_right (min_le_left u v) lp.le) _).trans left) right im
  obtain ⟨db, bb⟩ := hb z ((sub_le_sub_left
    (div_le_div_of_nonneg_right (min_le_right u v) lp.le) _).trans left) right im
  refine ⟨(db.sub da).div_const _, ?_⟩
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos np, div_mul_eq_mul_div]
  refine div_le_div_of_nonneg_right ((norm_sub_le _ _).trans ?_) np.le
  rw [add_mul]
  exact add_le_add bb ba

end RootSieve.PrimeSeries
