import SquareAverage

namespace RootSieve.Square
open Finset Polynomial

variable {f : ℤ[X]} {chosen : Finset ℕ}

private theorem sum_over_pool (free : ∀ d ∈ chosen, Squarefree d)
    (F : ℕ → Bool → ℝ) (nn : ∀ p k, 0 ≤ F p k) :
    (∑ d ∈ chosen, ∏ p ∈ pool chosen, F p (decide (p ∈ d.primeFactors))) ≤
      ∏ p ∈ pool chosen, (F p true + F p false) := by
  rw [← subset_product]
  have sub : chosen.image Nat.primeFactors ⊆ (pool chosen).powerset := by
    intro s hs
    obtain ⟨d, hd, rfl⟩ := mem_image.mp hs
    exact mem_powerset.mpr (factors_subset hd)
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => prod_nonneg
    (fun p _ => nn p _)))
  rw [sum_image (factors_inj free)]

private theorem local_bound {r : ℝ} (hr : 0 ≤ r) (k : Bool) :
    (|coeff r true true k| + |coeff r true false k|) +
    (|coeff r false true k| + |coeff r false false k|) ≤
      (1 + r) ^ 2 * (if k then 3 else 1) := by
  cases k
  · simp only [coeff, paired, Bool.false_eq_true, ite_false, ite_true,
      mul_one, one_mul, abs_of_nonneg hr, abs_of_nonneg (mul_nonneg hr hr), abs_one]
    exact le_of_eq (by ring)
  · have ht : |1 - r*r| ≤ 1 + r*r := by
      rw [abs_le]
      constructor <;> nlinarith
    have hn : |-1 - r| = 1 + r := by rw [abs_of_nonpos (by linarith)]; ring
    simp only [coeff, paired, Bool.false_eq_true, ite_false, ite_true, mul_one, one_mul,
      neg_mul_neg, hn, sub_self, abs_zero]
    nlinarith

theorem lambda_bound (hf : NoFixedPrime f) (free : ∀ d ∈ chosen, Squarefree d) (s : Finset ℕ) :
    |lambda f chosen s| ≤ (∏ p ∈ pool chosen, (1 + ratio f p)) ^ 2 * 3 ^ s.card := by
  by_cases sub : s ⊆ pool chosen
  swap
  · rw [lambda, ite_eq_right sub, abs_zero]
    positivity
  let F (p : ℕ) (a b : Bool) := |coeff (ratio f p) a b (decide (p ∈ s))|
  have nn (p : ℕ) (a b : Bool) : 0 ≤ F p a b := abs_nonneg _
  let H (p : ℕ) (a : Bool) := F p a true + F p a false
  rw [lambda, ite_eq_left sub]
  calc
    _ ≤ ∑ d ∈ chosen, ∏ p ∈ pool chosen, H p (decide (p ∈ d.primeFactors)) := by
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun d _ => ?_)
      refine (abs_sum_le_sum_abs _ _).trans ?_
      simp only [term, Finset.abs_prod]
      exact sum_over_pool free (fun p => F p (decide (p ∈ d.primeFactors))) (fun p => nn p _)
    _ ≤ ∏ p ∈ pool chosen, (H p true + H p false) :=
      sum_over_pool free H (fun p a => add_nonneg (nn p a _) (nn p a _))
    _ ≤ ∏ p ∈ pool chosen, (1 + ratio f p) ^ 2 * (if decide (p ∈ s) then 3 else 1) := by
      apply Finset.prod_le_prod₀
      · intro p _
        unfold H F
        positivity
      · exact fun p _ => local_bound (ratio_nonneg hf p) _
    _ = _ := by
      rw [prod_mul_distrib, ← prod_pow]
      congr 1
      rw [← prod_const]
      symm
      apply prod_subset_one_on_sdiff sub
      · intro p hp
        simp [(mem_sdiff.mp hp).2]
      · intro p hp
        simp [hp]

theorem H0_one_le (hf : NoFixedPrime f) (one : 1 ∈ chosen) : 1 ≤ H0 f chosen := by
  have lower := single_le_sum (f := fun d : ℕ => ∏ p ∈ d.primeFactors, ratio f p)
    (fun _ _ => prod_nonneg fun p _ => ratio_nonneg hf p) one
  simpa [H0] using lower

theorem lambda_bound_mass (hf : NoFixedPrime f) (free : ∀ d ∈ chosen, Squarefree d)
    (large : 1 ≤ H0 f chosen) (s : Finset ℕ) :
    |lambda f chosen s| ≤ (H0 f chosen * ∏ p ∈ pool chosen, (1 + ratio f p)) ^ 2 * 3 ^ s.card := by
  refine (lambda_bound hf free s).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ large))
    (by positivity)

end RootSieve.Square
