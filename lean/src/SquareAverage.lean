import SquareExpansion

namespace RootSieve.Square
open Finset Polynomial

variable {f : ℤ[X]} {chosen : Finset ℕ}

theorem factors_inj (free : ∀ d ∈ chosen, Squarefree d) :
    Set.InjOn Nat.primeFactors (↑chosen : Set ℕ) := by
  intro d hd e he same
  rw [← Nat.prod_primeFactors_of_squarefree (free d hd),
    ← Nat.prod_primeFactors_of_squarefree (free e he), same]

private theorem local_average (hf : NoFixedPrime f) {p : ℕ} (hp : p.Prime) (a b : Bool) :
    coeff (ratio f p) a b true * (((rootsAt f p).card : ℝ) / p) + paired a b (ratio f p) =
      if a = b then (if a then ratio f p else 1) else 0 := by
  have pp : 0 < (p : ℝ) := by exact_mod_cast hp.pos
  have gap : 0 < (p : ℝ) - (rootsAt f p).card := sub_pos.mpr (by
    exact_mod_cast (local_bounds hf hp).2)
  cases a <;> cases b <;> simp [coeff, paired, ratio] <;> field_simp <;> ring

theorem square_average (hf : NoFixedPrime f) (free : ∀ d ∈ chosen, Squarefree d) :
    (∑ s ∈ support chosen, lambda f chosen s * ∏ p ∈ s, ((rootsAt f p).card : ℝ) / p) =
      H0 f chosen := by
  rw [lambda_eval, H0]
  apply sum_congr rfl
  intro d hd
  rw [sum_eq_single_of_mem d hd]
  · symm
    apply prod_subset_one_on_sdiff (factors_subset hd)
    · intro p hp
      rw [local_average hf (pool_prime (mem_sdiff.mp hp).1)]
      simp [(mem_sdiff.mp hp).2]
    · intro p hp
      rw [local_average hf (Nat.prime_of_mem_primeFactors hp)]
      simp [hp]
  · intro e he hne
    have different : d.primeFactors ≠ e.primeFactors :=
      fun h => hne (factors_inj free hd he h).symm
    have witness : ∃ p ∈ pool chosen, decide (p ∈ d.primeFactors) ≠ decide (p ∈ e.primeFactors) := by
      by_contra! h
      apply different
      ext p
      by_cases hp : p ∈ pool chosen
      · simpa only [decide_eq_true_eq] using
          (show decide (p ∈ d.primeFactors) = true ↔ decide (p ∈ e.primeFactors) = true by
            rw [h p hp])
      · exact iff_of_false (fun hm => hp (factors_subset hd hm))
          (fun hm => hp (factors_subset he hm))
    obtain ⟨p, hp, off⟩ := witness
    apply prod_eq_zero hp
    rw [local_average hf (pool_prime hp), ite_eq_right off]

theorem square_average_table (hf : NoFixedPrime f) (free : ∀ d ∈ chosen, Squarefree d)
    {R : Table} (full : Full f R) :
    (∑ s ∈ support chosen, lambda f chosen s * ∏ p ∈ s, ((R p).card : ℝ) / p) =
      H0 f chosen := by
  refine Eq.trans ?_ (square_average hf free)
  apply sum_congr rfl
  intro s hs
  congr 1
  apply prod_congr rfl
  intro p hp
  rw [full p (pool_prime (mem_powerset.mp hs hp))]

end RootSieve.Square
