import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.Linarith

namespace RootSieve
open Real Filter

/-- The interval length and the prime cutoff in section 7, with no exceptional primes. -/
theorem scales {c : ℝ} (hc : 0 < c) : ∀ᶠ k : ℕ in atTop,
    let L := log k
    let t := log L
    let m := ⌈(k : ℝ) ^ 2 * exp (-c * t ^ 2)⌉₊
    let Z := ⌊(k : ℝ) * L ^ 3⌋₊
    2 ≤ L ∧ 1 ≤ t ∧ 1 ≤ Z ∧ (k : ℝ) * L ^ 3 / 2 ≤ Z ∧ log Z ≤ L + 3 * t ∧
    2 * L - c * t ^ 2 ≤ log m ∧ log m ≤ 3 * L ∧ L ≤ log m ∧
    L / 4 ≤ log m - log Z ∧ (k : ℝ) * L ^ 3 ≤ m := by
  have hkTop : Tendsto (fun k : ℕ => (k : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hLTop := tendsto_log_atTop.comp hkTop
  have htTop := tendsto_log_atTop.comp hLTop
  have small := ((isLittleO_pow_exp_atTop (n := 2)).const_mul_left (c + 3)).bound
    (show (0 : ℝ) < 1 / 2 by norm_num)
  filter_upwards [hkTop.eventually (eventually_ge_atTop 2),
    hLTop.eventually (eventually_ge_atTop 2), htTop.eventually (eventually_ge_atTop 1),
    htTop.eventually small] with k hk hL ht hs
  intro L t m Z
  change 2 ≤ L at hL
  change 1 ≤ t at ht
  have hk0 : 0 < (k : ℝ) := by linarith only [hk]
  have hL0 : 0 < L := by linarith only [hL]
  change ‖(c + 3) * t ^ 2‖ ≤ 1 / 2 * ‖exp (log L)‖ at hs
  rw [exp_log hL0, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hL0] at hs
  have margin : c * t ^ 2 + 3 * t ≤ L / 2 := by
    nlinarith only [(le_abs_self _).trans hs, ht]
  have hcut : 2 ≤ (k : ℝ) * L ^ 3 :=
    hk.trans (le_mul_of_one_le_right hk0.le (one_le_pow₀ (by linarith only [hL])))
  have hZ : 1 ≤ Z := (Nat.one_le_floor_iff _).mpr (by linarith only [hcut])
  have hZ0 : 0 < (Z : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt hZ
  have hhalf : (k : ℝ) * L ^ 3 / 2 ≤ Z := by
    have h : (k : ℝ) * L ^ 3 < Z + 1 := Nat.lt_floor_add_one _
    linarith only [hcut, h]
  have cutLog : log ((k : ℝ) * L ^ 3) = L + 3 * t := by
    rw [log_mul hk0.ne' (pow_ne_zero _ hL0.ne'), log_pow]
    norm_num [L, t]
  have hlogZ : log Z ≤ L + 3 * t :=
    (log_le_log hZ0 (Nat.floor_le (by positivity : 0 ≤ (k : ℝ) * L ^ 3))).trans_eq cutLog
  have hraw : 0 < (k : ℝ) ^ 2 * exp (-c * t ^ 2) := by positivity
  have hceil : (k : ℝ) ^ 2 * exp (-c * t ^ 2) ≤ m := Nat.le_ceil _
  have hm0 := hraw.trans_le hceil
  have lower := log_le_log hraw hceil
  rw [log_mul (pow_ne_zero _ hk0.ne') (exp_pos _).ne', log_pow, log_exp,
    Nat.cast_ofNat, neg_mul, ← sub_eq_add_neg] at lower
  have hm : m ≤ k ^ 2 := by
    apply Nat.ceil_le.mpr
    rw [Nat.cast_pow]
    exact mul_le_of_le_one_right (sq_nonneg _) (exp_le_one_iff.mpr (by
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) (sq_nonneg _)))
  have upper : log m ≤ 3 * L := by
    have h := log_le_log hm0 (show (m : ℝ) ≤ (k : ℝ) ^ 2 by exact_mod_cast hm)
    rw [log_pow, Nat.cast_ofNat] at h
    linarith only [h, hL]
  refine ⟨hL, ht, hZ, hhalf, hlogZ, lower, upper, ?_, ?_, ?_⟩
  · linarith only [lower, margin, hL, ht]
  · linarith only [lower, margin, hL, hlogZ]
  · apply (log_le_log_iff (by positivity) hm0).mp
    rw [cutLog]
    linarith only [lower, margin, hL]

end RootSieve
