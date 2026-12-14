import Convolution
import LogPrimitive
import Mathlib.Tactic.Linarith

namespace RootSieve
open Real Finset

theorem sqSum_mono {w : ℕ → ℝ} (hw : ∀ p, 0 ≤ w p) : Monotone (sqSum w) := by
  intro x y h
  exact sum_le_sum_of_subset_of_nonneg
    (filter_subset_filter _ (Icc_subset_Icc_right (Nat.floor_mono h)))
    (fun _ _ _ => prod_nonneg fun p _ => hw p)

theorem log_convolution {w : ℕ → ℝ} (hw : ∀ p, 0 ≤ w p) {A B : ℝ}
    (first : ∀ x : ℝ, 1 ≤ x → |(∑ p ∈ Nat.primesLE ⌊x⌋₊, w p * log p) - log x| ≤ A)
    (second : ∀ P : Finset ℕ, (∀ p ∈ P, Nat.Prime p) → ∑ p ∈ P, w p ^ 2 * log p ≤ B)
    (t : ℝ) : |t * sqSum w (exp t) - 2 * logPrimitive w t| ≤ (A + B) * sqSum w (exp t) := by
  let S := (Icc 1 ⌊exp t⌋₊).filter Squarefree
  let W (d : ℕ) := ∏ p ∈ d.primeFactors, w p
  let U := ∑ d ∈ S, W d * ∑ p ∈ Nat.primesLE ⌊exp t / d⌋₊, w p * log p
  have pos (d : ℕ) : 0 ≤ W d := prod_nonneg fun p _ => hw p
  have main : |U - logPrimitive w t| ≤ sqSum w (exp t) * A := by
    unfold U logPrimitive sqSum
    rw [← sum_sub_distrib, sum_mul]
    apply (abs_sum_le_sum_abs ..).trans
    apply sum_le_sum
    intro d hd
    obtain ⟨hd1, hd2⟩ := mem_Icc.mp (mem_filter.mp hd).1
    have dp : (0 : ℝ) < d := by exact_mod_cast (show 0 < d from hd1)
    have le : (1 : ℝ) ≤ exp t / d := (one_le_div dp).mpr
      ((Nat.le_floor_iff (exp_pos t).le).mp hd2)
    have h := first _ le
    rw [log_div (exp_pos t).ne' dp.ne', log_exp] at h
    unfold W
    rw [← mul_sub, abs_mul, abs_of_nonneg (pos d)]
    exact mul_le_mul_of_nonneg_left h (pos d)
  have eq : t * sqSum w (exp t) - logPrimitive w t = ∑ d ∈ S, W d * log d := by
    unfold sqSum logPrimitive
    rw [mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro d _
    unfold W
    ring
  have err := sq_convolution_error w (exp t) hw
  rw [← sq_convolution] at err
  have nonneg : 0 ≤ sqSum w (exp t) := sum_nonneg fun d _ => pos d
  have err' : |U - (t * sqSum w (exp t) - logPrimitive w t)| ≤ sqSum w (exp t) * B := by
    rw [eq]
    exact err.trans (mul_le_mul_of_nonneg_left
      (second _ (fun _ hp => Nat.prime_of_mem_primesLE hp)) nonneg)
  rw [show t * sqSum w (exp t) - 2 * logPrimitive w t =
    (t * sqSum w (exp t) - logPrimitive w t) - logPrimitive w t by ring]
  apply (abs_sub_le _ U _).trans
  rw [abs_sub_comm _ U]
  linarith only [main, err']

end RootSieve
