import ProfileDecay
import RealFrame

namespace RootSieve.Signed
open Real Finset Filter

theorem bottom_mono {x y : ℝ} (big : 16 ≤ x) (xy : x ≤ y) : bottom x ≤ bottom y := by
  have xp : 0 < x := by linarith
  have yp := xp.trans_le xy
  have hx : 1 ≤ log x := (le_log_iff_exp_le xp).mpr (by linarith [exp_one_lt_three])
  have hy := hx.trans (log_le_log xp xy)
  have cmp := log_le_sub_one_of_pos (div_pos yp xp)
  rw [log_div yp.ne' xp.ne'] at cmp
  have line := mul_le_mul_of_nonneg_right cmp xp.le
  rw [sub_mul (y / x), div_mul_cancel₀ _ xp.ne'] at line
  unfold bottom
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [line, mul_nonneg (sub_nonneg.mpr xy) (sub_nonneg.mpr hx)]

noncomputable def rate (h v : ℝ) := exp (-1.01 * max (h / v) 3)

theorem rate_lower {h v : ℝ} (big : 16 ≤ h) (bv : bottom h ≤ v) (vp : 0 < v) :
    1 / h ^ 1500 ≤ rate h v := by
  have hp : 0 < h := by linarith
  have hl : 1 ≤ log h := (le_log_iff_exp_le hp).mpr (by linarith [exp_one_lt_three])
  have top : h / v ≤ 1000 * log h := by
    rw [bottom, div_le_iff₀ (by positivity)] at bv
    exact (div_le_iff₀ vp).mpr (by linarith only [bv])
  have sm := max_le top (show 3 ≤ 1000 * log h by linarith)
  rw [rate, ← log_le_log_iff (by positivity) (exp_pos _), log_div one_ne_zero (by positivity),
    log_one, log_pow, log_exp]
  norm_num
  linarith only [sm, hl]

theorem crude_defect {m : ℕ} {a h v : ℝ} (ha : 0 < a) (hp : 0 < h) (hv : 1 ≤ v)
    (frame : RealFrame m h) (R : Table) (i : Bool) :
    |defect profile a i R m h v| ≤ (2 + 2 * a) * h ^ 2 := by
  classical
  have bound : count R m v ≤ m := (card_le_card (filter_subset _ _)).trans_eq (card_range _)
  have cnt : (count R m v : ℝ) ≤ 2 * exp h := by
    linarith only [Nat.cast_le (α := ℝ) |>.mpr bound, (abs_le.mp frame.error).2,
      one_le_exp_iff.mpr hp.le]
  have pay : a * cost h * count R m v ≤ 2 * a * h ^ 2 := by
    refine (mul_le_mul_of_nonneg_left cnt (by unfold cost; positivity : 0 ≤ a * cost h)).trans_eq ?_
    unfold cost
    field_simp
  have scaled := Jacobsthal.Signed.Boundary.Linear.scaled_bounds i (h / v)
  have main : |model profile i h v| ≤ 2 * h ^ 2 := by
    change |h * (h / v * Jacobsthal.Signed.Boundary.Linear.scaled i (h / v))| ≤ _
    rw [abs_of_nonneg (mul_nonneg hp.le (mul_nonneg (by positivity) scaled.1))]
    exact (mul_le_mul_of_nonneg_left
      (mul_le_mul (div_le_self hp.le hv) scaled.2 scaled.1 hp.le) hp.le).trans_eq (by ring)
  have unit : |sign i| = 1 := by cases i <;> norm_num [sign]
  rw [defect, abs_mul, unit, one_mul]
  apply (abs_sub _ _).trans
  rw [abs_of_nonneg (show 0 ≤ a * cost h * count R m v by unfold cost; positivity)]
  linarith only [main, pay]

end RootSieve.Signed
