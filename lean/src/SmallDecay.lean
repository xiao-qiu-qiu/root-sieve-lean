import TransferError
import Mathlib.Analysis.Complex.ExponentialBounds

namespace RootSieve.Signed
open Real Filter

theorem small_decay (B : ℝ) (hb : 1 ≤ B) : ∀ᶠ h : ℝ in atTop,
    let j := ⌊500 * log h⌋₊
    1 ≤ j ∧ exp (j * bottom h) * B ^ j ≤ exp h / h ^ 1600 ∧
    (100 : ℝ)⁻¹ ^ j * exp (100 * (2 * log h)) ≤ 1 / h ^ 1600 := by
  have h100 : 4 < log 100 := by
    rw [lt_log_iff_exp_lt (by norm_num)]
    calc
      exp 4 = exp 1 ^ 4 := by rw [← exp_nat_mul]; norm_num
      _ ≤ (3 : ℝ) ^ 4 := pow_le_pow_left₀ (exp_pos _).le exp_one_lt_three.le _
      _ < _ := by norm_num
  have hB := log_nonneg hb
  have bp := zero_lt_one.trans_le hb
  have small := (isLittleO_log_id_atTop.const_mul_left (500 * log B + 1600)).bound
    (show (0 : ℝ) < 1 / 2 by norm_num)
  filter_upwards [eventually_gt_atTop (1 : ℝ),
    tendsto_log_atTop.eventually (eventually_ge_atTop 1), small] with h hh hl hs
  intro j
  have hp := zero_lt_one.trans hh
  have lp := log_pos hh
  have hj : (j : ℝ) ≤ 500 * log h := Nat.floor_le (by positivity)
  have hj' : 500 * log h < (j : ℝ) + 1 := Nat.lt_floor_add_one _
  refine ⟨(Nat.one_le_floor_iff _).mpr (by linarith only [hl]), ?_, ?_⟩
  · have half : (j : ℝ) * bottom h ≤ h / 2 := by
      unfold bottom
      field_simp
      linarith only [hj]
    simp only [id_eq, Real.norm_eq_abs, abs_of_pos hp] at hs
    apply (log_le_log_iff (by positivity) (by positivity)).mp
    rw [log_mul (by positivity) (by positivity), log_div (by positivity) (by positivity),
      log_exp, log_exp, log_pow, log_pow, Nat.cast_ofNat]
    linarith only [half, mul_le_mul_of_nonneg_right hj hB, (le_abs_self _).trans hs]
  · apply (log_le_log_iff (by positivity) (by positivity)).mp
    rw [log_mul (by positivity) (by positivity), log_div (by positivity) (by positivity),
      log_exp, log_pow, log_pow, log_inv, log_one, Nat.cast_ofNat]
    linarith only [hl, hj', mul_le_mul_of_nonneg_left h100.le (Nat.cast_nonneg (α := ℝ) j)]

end RootSieve.Signed
