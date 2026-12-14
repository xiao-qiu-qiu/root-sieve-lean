import PrimePerronExp

namespace RootSieve.PrimeSeries
open Finset Real Filter
open scoped ArithmeticFunction.vonMangoldt

private theorem absorb {b C : ℝ} (hb : 0 < b) (hc : 0 < C) (A : ℕ) :
    ∀ᶠ y : ℝ in atTop, ∀ x : ℝ, 2 ≤ x → x ≤ 2*y → y ≤ 2*x →
      C * y * exp (-b * √(log y)) ≤ x / (log x)^A := by
  let K := C * 2 * 2^A
  have kp : 0 < K := by unfold K; positivity
  have decay := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (2 * (A : ℝ)) b hb).comp
    (tendsto_sqrt_atTop.comp tendsto_log_atTop)
  filter_upwards [eventually_ge_atTop (2 : ℝ), decay.eventually_le_const (one_div_pos.mpr kp)]
    with y hy small x hx below above
  have yp : 0 < y := by linarith
  have xp : 0 < x := by linarith
  have ly := log_pos (by linarith : 1 < y)
  have lx := log_pos (by linarith : 1 < x)
  have compare := log_le_log xp below
  rw [log_mul (by norm_num) yp.ne'] at compare
  have lxy : log x ≤ 2*log y := by linarith [log_le_log (by norm_num : (0 : ℝ) < 2) hy]
  simp only [Function.comp_def, rpow_mul (sqrt_nonneg _), rpow_two, sq_sqrt ly.le,
    rpow_natCast, le_div_iff₀ kp] at small
  rw [le_div_iff₀ (pow_pos lx _)]
  calc
    _ ≤ C * (2*x) * exp (-b * √(log y)) * (2 * log y)^A := by gcongr
    _ ≤ x := by
      unfold K at small
      convert mul_le_mul_of_nonneg_right small xp.le using 1 <;> ring

theorem perron {a : ℕ → ℝ} (ha : ∀ n, |a n| ≤ Λ n) (input : PerronInput a) (A : ℕ) :
    ∀ᶠ x : ℝ in atTop, |∑ n ∈ Icc 1 ⌊x⌋₊, a n| ≤ x / (log x)^A := by
  obtain ⟨C, b, hc, hb, bound⟩ := perron_exp ha input
  have grow : Tendsto (fun x : ℝ => (⌊x⌋₊ : ℝ) + 1/2) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_right (by norm_num : (0 : ℝ) ≤ 1/2))
      (tendsto_natCast_atTop_atTop.comp tendsto_nat_floor_atTop)
  filter_upwards [eventually_ge_atTop (2 : ℝ), tendsto_nat_floor_atTop.eventually bound,
    grow.eventually (absorb hb hc A)] with x hx est compare
  refine est.trans (compare x hx ?_ ?_)
  · linarith [Nat.lt_floor_add_one x]
  · linarith [Nat.floor_le (by linarith : 0 ≤ x)]

end RootSieve.PrimeSeries
