import MertensRatio
import EulerBound
import Mathlib.Analysis.PSeries

namespace RootSieve
open Real Polynomial

private theorem summable_sq {w : ℕ → ℝ} (hw : ∀ p, 0 ≤ w p) (C : ℝ)
    (h : ∀ p : ℕ, w p ≤ C / p) : Summable (fun p => w p ^ 2) := by
  have s := (summable_one_div_nat_pow.mpr (by decide : 1 < 2)).mul_left (C ^ 2)
  refine s.of_nonneg_of_le (fun p => sq_nonneg _) fun p => ?_
  exact (pow_le_pow_left₀ (hw p) (h p) 2).trans_eq (by rw [div_pow, mul_one_div])

theorem ratio_square {f : ℤ[X]} (hf : NoFixedPrime f) :
    Summable (fun p => ratio f p ^ 2) := by
  apply summable_sq (ratio_nonneg hf) ((f.natDegree : ℝ) * (f.natDegree + 1 : ℝ))
  intro p
  by_cases hp : p.Prime
  · exact (ratio_bounds hf hp).2
  · rw [show ratio f p = 0 by simp [ratio, rootsAt, hp]]
    positivity

theorem ordinary_square : Summable (fun p => ordinary p ^ 2) := by
  apply summable_sq ordinary_nonneg 2
  intro p
  by_cases hp : p.Prime
  · have h : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
    rw [ordinary, ite_eq_left hp, div_le_div_iff₀ (by linarith) (by linarith)]
    linarith
  · rw [ordinary, ite_eq_right hp]
    positivity

end RootSieve
