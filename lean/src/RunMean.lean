import RunBudget

noncomputable section
namespace RootSieve.Signed
open Real Filter Polynomial

namespace Node

theorem total_sum (X : ℕ) (b : ℝ) (n : Node) (pay : Node → ℝ) :
    total X b n pay = ∑ j : Fin (leaves b n).length,
      mass X ((leaves b n).get j) * pay ((leaves b n).get j) := by
  let l := leaves b n
  let f := fun z => mass X z * pay z
  change (l.map f).sum = ∑ j, (f ∘ l.get) j
  rw [← List.sum_ofFn, ← List.map_ofFn, List.ofFn_get]

theorem total_mono {X : ℕ} {b : ℝ} {n : Node} {g k : Node → ℝ}
    (le : ∀ z ∈ leaves b n, g z ≤ k z) : total X b n g ≤ total X b n k := by
  rw [total_sum, total_sum]
  exact Finset.sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_left (le _ (List.get_mem _ j)) (mass_nonneg _ _)

theorem total_mul (X : ℕ) (b : ℝ) (n : Node) (c : ℝ) (g : Node → ℝ) :
    total X b n (fun z => c * g z) = c * total X b n g := by
  rw [total_sum, total_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm ..

end Node

namespace Window
open Node

def value (a K : ℝ) (t : Window) := energy a K t.R t.X

private theorem mass_lower {e : ℝ} (lo : 0 ≤ e) (hi : e ≤ 1/2) :
    exp (-2 * e) ≤ 1 - e := by
  rw [neg_mul, exp_neg, inv_le_iff_one_le_mul₀ (exp_pos _)]
  have linear := add_one_le_exp (2*e)
  nlinarith only [mul_le_mul_of_nonneg_right linear (by linarith : 0 ≤ 1-e),
    mul_le_mul_of_nonneg_left hi lo]

variable {f : ℤ[X]} {a K C c U : ℝ} {X : ℕ} {R : Table}

theorem Control.mean (ctrl : Control f a K C c U) (full : Full f R) (vx : c*U/2 ≤ log X) :
    exp (-2 * room C c U X) ≤ sum (run (cut c U) U X R) (fun _ => 1) ∧
    sum (run (cut c U) U X R) (value a K) ≤ exp (2 * room C c U X) * energy a K R X := by
  induction X using Nat.strong_induction_on generalizing R with
  | ind X ih =>
    have e1 := ctrl.one X vx R full
    have ep := zero_lt_one.trans_le e1
    have rn := ctrl.room_nonneg X
    by_cases act : 2 * U < log X
    swap
    · rw [Window.stop (le_of_not_gt act), sum_single, sum_single]
      exact ⟨exp_le_one_iff.mpr (by linarith),
        le_mul_of_one_le_left ep.le (one_le_exp_iff.mpr (by linarith))⟩
    let b := cut c U X
    let e := Jacobsthal.Return.Schedule.loss C c (log X/U)
    let r := room C c U X - e
    have en : 0 ≤ e := ctrl.loss_nonneg act
    obtain ⟨big, _, fits⟩ := ctrl.scale.bounds X act
    have bp : 0 < b := by unfold b; linarith
    have rootValid := valid_root full bp fits
    have localBound := ctrl.estimates X act R full
    have small : exp (-2*e) ≤ total X b (root X R) (fun _ => 1) := by
      apply (mass_lower en (ctrl.tiny X act)).trans
      have low := (abs_le.mp localBound.norm).1
      rw [ctrl.cost X act] at low
      unfold b e
      linarith only [low]
    have large : total X b (root X R) (after a K) ≤ exp (2*e) * energy a K R X := by
      apply localBound.mean.trans
      rw [ctrl.cost X act]
      calc
        _ ≤ (1+e) * energy a K R X := by nlinarith only [mul_le_mul_of_nonneg_left e1 en]
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith [add_one_le_exp (2*e)]) ep.le
    have sub (z : Node) (hz : z ∈ leaves b (root X R)) :
        exp (-2*r) ≤ sum (run (cut c U) U z.restart z.R) (fun _ => 1) ∧
        sum (run (cut c U) U z.restart z.R) (value a K) ≤ exp (2*r) * after a K z := by
      obtain ⟨valid, endpt⟩ := rootValid.leaf hz
      have dec := (valid.restart_shrink big endpt).2.2
      have low := ctrl.scale.lower act valid endpt
      have submean := ih _ dec valid.full low
      have drop : room C c U z.restart ≤ r := le_sub_iff_add_le.mpr (ctrl.drop act valid endpt)
      have pos : 0 ≤ after a K z := zero_le_one.trans (ctrl.one _ low _ valid.full)
      exact ⟨(exp_le_exp.mpr (by linarith only [drop])).trans submean.1,
        submean.2.trans (mul_le_mul_of_nonneg_right (exp_le_exp.mpr (by linarith only [drop])) pos)⟩
    rw [sum_step full big fits act, sum_step full big fits act]
    constructor
    · rw [show -2 * room C c U X = -2*r + -2*e by unfold r; ring, exp_add]
      refine (mul_le_mul_of_nonneg_left small (exp_pos _).le).trans ?_
      rw [← total_mul]
      exact total_mono fun z hz => (mul_one _).le.trans (sub z hz).1
    · have cmp := mul_le_mul_of_nonneg_left large (exp_pos (2*r)).le
      rw [← total_mul, ← mul_assoc, ← exp_add, show 2*r+2*e = 2*room C c U X by unfold r; ring] at cmp
      exact le_trans (total_mono fun z hz => (sub z hz).2) cmp

end Window
end RootSieve.Signed
