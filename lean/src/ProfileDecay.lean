import TransferError
import JacobsthalLinear

namespace RootSieve.Signed
open Real Filter

theorem profile_decay : ∀ᶠ h : ℝ in atTop, ∀ i : Bool,
    |model profile i h (bottom h) - exp (-eulerMascheroniConstant) * h ^ 2 / bottom h| ≤
      1 / h ^ 1550 := by
  obtain ⟨C, _, hC⟩ := Jacobsthal.Signed.Boundary.Linear.factorial_decay
  filter_upwards [eventually_gt_atTop (1 : ℝ), eventually_ge_atTop (2 * C),
    tendsto_log_atTop.eventually (eventually_ge_atTop 1)] with h hh hc hl i
  have hp := zero_lt_one.trans hh
  have ratio : h / bottom h = 1000 * log h := by
    unfold bottom
    rw [div_div_eq_mul_div, mul_div_cancel_left₀ _ hp.ne']
  have high : 2 ≤ h / bottom h := by linarith only [ratio, hl]
  obtain ⟨n, hn, hfac⟩ := hC _ high
  have err := Jacobsthal.Signed.Boundary.Linear.profile_error i n
    (show (n : ℝ) + 1 ≤ h / bottom h by linarith only [hn])
  rw [Jacobsthal.Signed.Boundary.Linear.profile, max_eq_right (by linarith only [high]),
    Jacobsthal.Signed.Boundary.Linear.scaled] at err
  have decay : exp (-2 * (h / bottom h)) = 1 / h ^ 2000 := by
    rw [ratio, show -2 * (1000 * log h) = -((2000 : ℕ) * log h) by norm_num; ring,
      exp_neg, exp_nat_mul, exp_log hp, one_div]
  rw [decay] at hfac
  rw [model, show exp (-eulerMascheroniConstant) * h ^ 2 / bottom h =
    h * (h / bottom h * exp (-eulerMascheroniConstant)) by ring,
    ← mul_sub, abs_mul, abs_of_pos hp]
  calc
    _ ≤ h * (2 * (1 / (n.factorial : ℝ))) := mul_le_mul_of_nonneg_left err hp.le
    _ ≤ h * (2 * (C * (1 / h ^ 2000))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hfac (by norm_num)) hp.le
    _ = h * (2 * C) / h ^ 2000 := by ring
    _ ≤ h ^ 2 / h ^ 2000 := by
      rw [sq]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hc hp.le) (by positivity)
    _ ≤ _ := by
      rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← pow_add]
      exact pow_le_pow_right₀ hh.le (by norm_num)

end RootSieve.Signed
