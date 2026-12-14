import Normalize
import ProfileDecay
import BottomCount

namespace RootSieve.Signed
open Real Filter Polynomial

theorem bottom_defect {f : ℤ[X]} (hf : NoFixedPrime f)
    (q1 : BandQ1 (fun p => (rootsAt f p).card)) {a D : ℝ} (ha : 0 < a)
    (asym : ∀ t : ℝ, 1 ≤ t → |sqSum (ratio f) (exp t) - a * t| ≤ D) :
    ∀ᶠ h : ℝ in atTop, ∀ (R : Table) (m : ℕ) (i : Bool), Full f R → RealFrame m h →
      |defect profile a i R m h (bottom h)| ≤ 1 / h ^ 1500 := by
  obtain ⟨V, hv, hlim⟩ := product_limit _ f.natDegree (fun _ hp => local_bounds hf hp) q1
  have unit := normalization hf asym hv hlim
  filter_upwards [bottom_count hf q1 hlim, profile_decay, eventually_ge_atTop (1 + 7*a)]
    with h cnt prof hh R m i full frame
  have one : 1 ≤ h := by linarith
  have hp := zero_lt_one.trans_le one
  have costp : 0 < a * cost h := by unfold cost; positivity
  have countErr := mul_le_mul_of_nonneg_left (cnt R m full frame) costp.le
  rw [← abs_of_pos costp, ← abs_mul, abs_of_pos costp, mul_sub,
    show a * cost h * (exp h * (V / bottom h)) =
      exp (-eulerMascheroniConstant) * h ^ 2 / bottom h by
        rw [← unit, cost]
        field_simp,
    show a * cost h * (7 * exp h / h ^ 1600) = 7 * a / h ^ 1598 by
      rw [cost, show h ^ 1600 = h ^ 1598 * h ^ 2 by rw [← pow_add]]
      field_simp] at countErr
  have sign_abs : |sign i| = 1 := by cases i <;> norm_num [sign]
  rw [defect, abs_mul, sign_abs, one_mul]
  refine (abs_sub_le _ (exp (-eulerMascheroniConstant) * h ^ 2 / bottom h) _).trans ?_
  rw [abs_sub_comm _ (a * cost h * _)]
  apply (add_le_add (prof i) countErr).trans
  calc
    _ ≤ 1 / h ^ 1501 + 7 * a / h ^ 1501 := by
      apply add_le_add <;> exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_right₀ one (by decide))
    _ ≤ _ := by
      rw [← add_div, pow_succ, div_le_div_iff₀ (by positivity) (by positivity), one_mul, mul_comm]
      exact mul_le_mul_of_nonneg_left hh (by positivity)

end RootSieve.Signed
