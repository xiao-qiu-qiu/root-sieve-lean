import Maximum
import H2ANT.PrimeDistribution.SiegelWalfisz

namespace RootSieve
open Finset Filter Real Polynomial H2ANT.PrimeDistribution
open scoped Topology

noncomputable def rootTheta (f : ℤ[X]) (x : ℝ) : ℝ :=
  ∑ p ∈ Nat.primesLE ⌊x⌋₊, ((rootsAt f p).card : ℝ) * log p

noncomputable def doubleTheta (f : ℤ[X]) (x : ℝ) : ℝ :=
  ∑ p ∈ Nat.primesLE ⌊x⌋₊ with 2 ≤ (rootsAt f p).card, log p

theorem quadratic_double_eq (x : ℝ) : doubleTheta (X ^ 2 + 1) x = thetaAP x 4 1 := by
  rw [doubleTheta, thetaAP_eq_sum_Ioc]
  apply sum_congr _ (fun _ _ => rfl)
  ext p
  rw [mem_filter, Nat.mem_primesLE, mem_filter, Finset.mem_Ioc, Nat.ModEq]
  by_cases hp : p.Prime
  · rw [quadratic_local p hp]
    by_cases h : p = 2
    · subst p
      norm_num
    by_cases hm : p % 4 = 1 <;> simp [hp, hp.pos, h, hm]
  · simp [hp]

/-- At the ramified prime 2 the root has multiplicity one in the residue table. -/
theorem quadratic_theta_eq {x : ℝ} (hx : 2 ≤ x) :
    rootTheta (X ^ 2 + 1) x = log 2 + 2 * thetaAP x 4 1 := by
  have h2 : 2 ∈ Nat.primesLE ⌊x⌋₊ := Nat.mem_primesLE.mpr
    ⟨Nat.le_floor (by simpa using hx), Nat.prime_two⟩
  rw [← quadratic_double_eq, doubleTheta, sum_filter, mul_sum]
  have single : log 2 = ∑ p ∈ Nat.primesLE ⌊x⌋₊, if p = 2 then log (p : ℝ) else 0 := by
    simp [h2]
  rw [single, ← sum_add_distrib, rootTheta]
  apply sum_congr rfl
  intro p hp
  rw [quadratic_local p (Nat.prime_of_mem_primesLE hp)]
  by_cases h : p = 2
  · simp [h]
  by_cases hm : p % 4 = 1 <;> simp [h, hm]

theorem mod_four_estimate : ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ᶠ x : ℝ in atTop,
    |thetaAP x 4 1 - x / 2| ≤ C * x * exp (-c * √(log x)) := by
  obtain ⟨C, hC, c, hc, bound⟩ := siegelWalfisz_thetaAP siegelWalfisz 1 zero_le_one
  refine ⟨C, c, hC, hc, ?_⟩
  filter_upwards [eventually_ge_atTop (2 : ℝ), tendsto_log_atTop.eventually_ge_atTop 4]
    with x hx hlog
  have hφ : Nat.totient 4 = 2 := by decide
  simpa only [hφ, Nat.cast_ofNat] using
    bound x 4 1 hx (by decide) (by simpa using hlog) (by decide)

/-- (D) with density 1/2 for the primes carrying two roots. -/
theorem quadratic_density : Tendsto (fun x : ℝ => doubleTheta (X ^ 2 + 1) x / x)
    atTop (𝓝 (1 / 2)) := by
  obtain ⟨C, c, _, hc, bound⟩ := mod_four_estimate
  have small := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 0 c hc).comp
    (tendsto_sqrt_atTop.comp tendsto_log_atTop)
  simp only [Function.comp_def, rpow_zero, one_mul] at small
  have lim := small.const_mul C
  rw [mul_zero] at lim
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ lim
  filter_upwards [bound, eventually_gt_atTop (0 : ℝ)] with x h hx
  rw [quadratic_double_eq, Real.norm_eq_abs, show thetaAP x 4 1 / x - 1 / 2 =
    (thetaAP x 4 1 - x / 2) / x by field_simp, abs_div, abs_of_pos hx, div_le_iff₀ hx]
  exact h.trans_eq (by ring)

/-- (Q1) for the actual residue tables of X² + 1, with every real log exponent. -/
theorem quadratic_q1 (A : ℝ) : ∀ᶠ x : ℝ in atTop,
    |rootTheta (X ^ 2 + 1) x - x| ≤ 3 * x / log x ^ A := by
  obtain ⟨C, c, hC, hc, bound⟩ := mod_four_estimate
  have small := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (2 * A) c hc).comp
    (tendsto_sqrt_atTop.comp tendsto_log_atTop)
  filter_upwards [bound, eventually_ge_atTop (2 : ℝ),
    small.eventually_lt_const (one_div_pos.mpr hC),
    (isLittleO_log_rpow_rpow_atTop A zero_lt_one).bound one_pos] with x h hx hs hpow
  have hx0 : 0 < x := by linarith
  have hl : 0 < log x := log_pos (by linarith)
  have hp : 0 < log x ^ A := rpow_pos_of_pos hl _
  simp only [Function.comp_def, rpow_mul (sqrt_nonneg _), rpow_two, sq_sqrt hl.le,
    lt_div_iff₀ hC] at hs
  simp only [Real.norm_eq_abs, abs_of_pos hp, rpow_one, abs_of_pos hx0, one_mul] at hpow
  have hmain : |thetaAP x 4 1 - x / 2| * log x ^ A ≤ x := by
    refine (mul_le_mul_of_nonneg_right h hp.le).trans ?_
    convert mul_le_mul_of_nonneg_right hs.le hx0.le using 1 <;> ring
  have htwo : |log 2| * log x ^ A ≤ x := by
    rw [abs_of_nonneg (log_nonneg (by norm_num : (1 : ℝ) ≤ 2))]
    have hlog : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact (mul_le_of_le_one_left hp.le hlog).trans hpow
  rw [quadratic_theta_eq hx, show log 2 + 2 * thetaAP x 4 1 - x =
    log 2 + 2 * (thetaAP x 4 1 - x / 2) by ring, le_div_iff₀ hp]
  refine (mul_le_mul_of_nonneg_right (abs_add_le _ _) hp.le).trans ?_
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith only [hmain, htwo]

end RootSieve
