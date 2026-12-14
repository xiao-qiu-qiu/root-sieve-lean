import IdealMangoldtBound
import BandMass
import H2ANT.PrimeDistribution.SiegelWalfisz
import Mathlib.NumberTheory.Chebyshev

namespace RootSieve
open Finset Real Filter H2ANT.PrimeDistribution
open ArithmeticFunction (vonMangoldt vonMangoldt_nonneg vonMangoldt_apply_prime)

private theorem theta_one (x : ℝ) : thetaAP x 1 1 = Chebyshev.theta x := by
  rw [thetaAP_eq_sum_Ioc, Chebyshev.theta]
  simp [Nat.ModEq, Nat.mod_one]

theorem ordinary_theta_estimate (A : ℕ) : ∀ᶠ x : ℝ in atTop,
    |Chebyshev.theta x - x| ≤ x / log x ^ A := by
  obtain ⟨C,hC,c,hc,bound⟩ := siegelWalfisz_thetaAP siegelWalfisz 1 zero_le_one
  have small := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (2 * (A : ℝ)) c hc).comp
    (tendsto_sqrt_atTop.comp tendsto_log_atTop)
  filter_upwards [eventually_ge_atTop (2 : ℝ), tendsto_log_atTop.eventually_ge_atTop 1,
    small.eventually_lt_const (one_div_pos.mpr hC)] with x hx hl hs
  have est := bound x 1 1 hx (by decide) (by simpa using hl) (by decide)
  rw [theta_one,Nat.totient_one,Nat.cast_one,div_one] at est
  have lp : 0 < log x := zero_lt_one.trans_le hl
  simp only [Function.comp_def, rpow_mul (sqrt_nonneg _), rpow_two, sq_sqrt lp.le,
    rpow_natCast, lt_div_iff₀ hC] at hs
  rw [le_div_iff₀ (by positivity)]
  refine (mul_le_mul_of_nonneg_right est (by positivity : 0 ≤ log x ^ A)).trans ?_
  convert mul_le_mul_of_nonneg_right hs.le (show 0 ≤ x by linarith) using 1 <;> ring

private theorem tail_estimate (A : ℕ) : ∀ᶠ x : ℝ in atTop,
    Chebyshev.psi x - Chebyshev.theta x ≤ 2 * x / log x ^ A := by
  have slow := (isLittleO_log_rpow_rpow_atTop ((A+1 : ℕ) : ℝ)
    (by norm_num : (0 : ℝ) < 1/2)).bound one_pos
  filter_upwards [slow,eventually_gt_atTop (1 : ℝ)] with x est hx
  have xp := zero_lt_one.trans hx
  have lp := log_pos hx
  rw [rpow_natCast, ← sqrt_eq_rpow, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    Real.norm_eq_abs, abs_of_nonneg (sqrt_nonneg _), one_mul] at est
  refine (Chebyshev.psi_sub_theta_le hx.le).trans ?_
  rw [le_div_iff₀ (by positivity)]
  have aux := mul_le_mul_of_nonneg_left est (sqrt_nonneg x)
  rw [pow_succ,← sq,sq_sqrt xp.le] at aux
  linarith only [aux]

variable (K : Type) [Field K] [NumberField K]

private theorem prime_power_loss (x : ℝ) :
    |(∑ n ∈ Icc 1 ⌊x⌋₊, (psiCoeff K n - vonMangoldt n)) -
      ((∑ p ∈ Nat.primesLE ⌊x⌋₊, (ideals K p : ℝ) * log p) - Chebyshev.theta x)| ≤
      ((Module.finrank ℚ K : ℝ) + 1) * (Chebyshev.psi x - Chebyshev.theta x) := by
  have same : Nat.primesLE ⌊x⌋₊ = (Icc 1 ⌊x⌋₊).filter Nat.Prime := by
    ext n
    rw [Nat.mem_primesLE,mem_filter,mem_Icc]
    exact ⟨fun h => ⟨⟨h.2.pos,h.1⟩,h.2⟩,fun h => ⟨h.1.2,h.2⟩⟩
  have eq : Ioc 0 ⌊x⌋₊ = Icc 1 ⌊x⌋₊ := by ext; simp [Nat.lt_iff_add_one_le]
  rw [Chebyshev.theta_eq_sum_primesLE, Chebyshev.psi, eq, same, ← sum_sub_distrib,
    sum_filter, ← sum_sub_distrib, sum_filter, ← sum_sub_distrib, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun n _ => ?_)
  by_cases prime : n.Prime
  · simp [prime, psiCoeff_prime K prime, vonMangoldt_apply_prime prime]
  rw [ite_eq_right prime, ite_eq_right prime, sub_zero, sub_zero]
  refine (abs_sub _ _).trans ?_
  rw [abs_of_nonneg (psiCoeff_nonneg K n),abs_of_nonneg vonMangoldt_nonneg,add_mul,one_mul]
  exact add_le_add_left (psiCoeff_le_vonMangoldt K n) _

theorem ideals_band_of_psi (h : ∀ A : ℕ, ∀ᶠ x : ℝ in atTop,
    |∑ n ∈ Icc 1 ⌊x⌋₊, (psiCoeff K n - vonMangoldt n) /
      ((Module.finrank ℚ K : ℝ) + 1)| ≤ x / log x ^ A) : BandQ1 (ideals K) := by
  intro A
  let d := (Module.finrank ℚ K : ℝ) + 1
  have dp : 0 < d := by unfold d; positivity
  refine ⟨3*d+1,by positivity,?_⟩
  filter_upwards [h A,ordinary_theta_estimate A,tail_estimate A] with x diff main tail
  rw [← sum_div, abs_div, abs_of_pos dp, div_le_iff₀ dp] at diff
  have loss := (prime_power_loss K x).trans (mul_le_mul_of_nonneg_left tail dp.le)
  rw [abs_le] at main diff loss ⊢
  simp only [d,div_eq_mul_inv] at diff main loss ⊢
  constructor <;> linarith only [main.1,main.2,diff.1,diff.2,loss.1,loss.2]

end RootSieve
