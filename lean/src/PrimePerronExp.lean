import PrimePerronShift

namespace RootSieve.PrimeSeries
open Finset Real Filter H2ANT.PrimeDistribution
open scoped ArithmeticFunction.vonMangoldt

theorem perron_exp {a : ℕ → ℝ} (ha : ∀ n, |a n| ≤ Λ n) (input : PerronInput a) :
    ∃ C b : ℝ, 0 < C ∧ 0 < b ∧ ∀ᶠ N : ℕ in atTop,
      let y := (N : ℝ) + 1/2
      |∑ n ∈ Icc 1 N, a n| ≤ C * y * exp (-b * √(log y)) := by
  obtain ⟨F, right, d, D, hd, small, hD, rect⟩ := input
  refine ⟨perronRectangleConstant d D, d/16, perronRectangleConstant_pos hd hD,
    by positivity, ?_⟩
  have grow : Tendsto (fun N : ℕ => (N : ℝ) + 1/2) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_right (by norm_num : (0 : ℝ) ≤ 1/2))
      tendsto_natCast_atTop_atTop
  have high : Tendsto (fun N : ℕ => √(log ((N : ℝ) + 1/2))) atTop atTop :=
    tendsto_sqrt_atTop.comp (tendsto_log_atTop.comp grow)
  have t := tendsto_exp_atTop.comp high
  have Lgrow : Tendsto (fun N : ℕ => log (exp (√(log ((N : ℝ) + 1/2))) + 3)) atTop atTop :=
    tendsto_log_atTop.comp (tendsto_atTop_mono
      (fun _ => le_add_of_nonneg_right (by norm_num : (0 : ℝ) ≤ 3)) t)
  filter_upwards [grow.eventually_ge_atTop (exp 16), eventually_ge_atTop 2,
    t.eventually_ge_atTop 2, Lgrow.eventually_ge_atTop 1, Lgrow.eventually rect]
    with N big hN tall highL good
  let y := (N : ℝ) + 1/2
  let T := exp (√(log y))
  let L := log (T + 3)
  let σ := 1 - d/L
  let c := 1 + 1/log y
  change 1 ≤ L at highL
  change 2 ≤ T at tall
  have ly : 16 ≤ log y := (le_log_iff_exp_le (by unfold y; positivity)).mpr big
  have lp : 0 < L := by linarith
  have sigma : 0 < σ := sub_pos.mpr
    ((div_lt_iff₀ lp).mpr (by linarith))
  have c1 : 1 < c := lt_add_of_pos_right _ (one_div_pos.mpr (by linarith))
  have c2 : c ≤ 1.5 := by
    have inv : 1/log y ≤ 1/16 := one_div_le_one_div_of_le (by norm_num) ly
    unfold c
    linarith
  have order : σ ≤ c := (sub_le_self _ (by positivity : 0 ≤ d/L)).trans c1.le
  have localBound (z : ℂ) (lo : σ ≤ z.re) (hi : z.re ≤ 1.5) (im : |z.im| ≤ T) :
      DifferentiableAt ℂ F z ∧ ‖F z‖ ≤ D * L^2 := by
    apply good z lo hi
    change |z.im| ≤ exp (log (T+3))
    rw [exp_log (by linarith)]
    linarith
  exact (shift_bound ha hN sigma order c1 c2 tall (by positivity : 0 ≤ D * L^2) right
    localBound).trans (perron_rectangle_error_le_explicit hd small hD y big)

end RootSieve.PrimeSeries
