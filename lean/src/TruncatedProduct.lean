import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

namespace RootSieve
open Finset Real

private theorem subset_log_moment (P : Finset ℕ) (w : ℕ → ℝ)
    (hw : ∀ p : ℕ, 0 ≤ w p) (hp : ∀ p ∈ P, Nat.Prime p) :
    ∑ S ∈ P.powerset, (∏ p ∈ S, w p) * (∑ p ∈ S, log p) ≤
      (∑ p ∈ P, w p * log p) * ∑ S ∈ P.powerset, ∏ p ∈ S, w p := by
  conv_lhs => simp only [mul_sum]
  calc
    _ = ∑ p ∈ P, ∑ S ∈ P.powerset.filter (p ∈ ·), (∏ q ∈ S, w q) * log p := by
      apply sum_comm'
      intro S p
      rw [mem_filter]
      exact ⟨fun h => ⟨h, mem_powerset.mp h.1 h.2⟩, fun h => h.1⟩
    _ ≤ _ := by
      rw [sum_mul]
      refine sum_le_sum fun p hP => ?_
      rw [mul_sum]
      have hl : 0 ≤ log p := log_nonneg (by exact_mod_cast (hp p hP).one_le)
      -- Deleting the marked prime injects its contribution into the full powerset.
      refine sum_le_sum_of_injOn (fun S => S.erase p) ?_ ?_ ?_ ?_
      · intro S hS T hT heq
        exact (insert_erase (mem_filter.mp hS).2).symm.trans
          ((congrArg (insert p) heq).trans (insert_erase (mem_filter.mp hT).2))
      · intro T hT
        obtain ⟨S, hS, rfl⟩ := mem_image.mp hT
        exact mem_powerset.mpr ((erase_subset p S).trans (mem_powerset.mp (mem_filter.mp hS).1))
      · intro S hS
        rw [← mul_prod_erase S w (mem_filter.mp hS).2]
        exact le_of_eq (mul_right_comm _ _ _)
      · exact fun S _ _ => mul_nonneg (mul_nonneg (hw p) hl) (prod_nonneg fun q _ => hw q)

/-- At least half of the Euler product survives the squarefree cutoff at `Q`. -/
theorem truncated_product (P : Finset ℕ) (w : ℕ → ℝ) (Q : ℕ) (hq : 1 < Q)
    (hp : ∀ p ∈ P, Nat.Prime p) (hw : ∀ p : ℕ, 0 ≤ w p)
    (small : ∑ p ∈ P, w p * log p ≤ log Q / 2) :
    (∏ p ∈ P, (1 + w p)) / 2 ≤
      ∑ d ∈ (Icc 1 Q).filter Squarefree, ∏ p ∈ d.primeFactors, w p := by
  let D (S : Finset ℕ) := ∏ p ∈ S, p
  let W (S : Finset ℕ) := ∏ p ∈ S, w p
  let T := P.powerset.filter fun S => D S ≤ Q
  have hw0 (S : Finset ℕ) : 0 ≤ W S := prod_nonneg fun p _ => hw p
  have hpr {S : Finset ℕ} (hS : S ∈ P.powerset) : ∀ p ∈ S, Nat.Prime p :=
    fun p h => hp p (mem_powerset.mp hS h)
  have hq' : 0 < log Q := log_pos (by exact_mod_cast hq)
  have moment : (∑ S ∈ P.powerset, W S * (∑ p ∈ S, log p)) ≤
      log Q / 2 * ∑ S ∈ P.powerset, W S :=
    (subset_log_moment P w hw hp).trans
      (mul_le_mul_of_nonneg_right small (sum_nonneg fun S _ => hw0 S))
  have cut : (∑ S ∈ P.powerset, W S) * log Q ≤
      (∑ S ∈ T, W S) * log Q + ∑ S ∈ P.powerset, W S * (∑ p ∈ S, log p) := by
    unfold T
    rw [sum_filter, sum_mul, sum_mul, ← sum_add_distrib]
    refine sum_le_sum fun S hS => ?_
    split_ifs with h
    · have hlogs : 0 ≤ ∑ p ∈ S, log p :=
        sum_nonneg fun p hsp => log_nonneg (by exact_mod_cast (hpr hS p hsp).one_le)
      exact le_add_of_nonneg_right (mul_nonneg (hw0 S) hlogs)
    · rw [zero_mul, zero_add]
      apply mul_le_mul_of_nonneg_left _ (hw0 S)
      have hlog := log_le_log (show 0 < (Q : ℝ) by positivity)
        (show (Q : ℝ) ≤ (D S : ℝ) by exact_mod_cast (le_of_not_ge h))
      unfold D at hlog
      rw [Nat.cast_prod, log_prod (fun p hsp => Nat.cast_ne_zero.mpr (hpr hS p hsp).ne_zero)] at hlog
      exact hlog
  rw [prod_one_add]
  change (∑ S ∈ P.powerset, W S) / 2 ≤ _
  refine le_trans (b := ∑ S ∈ T, W S) ?_ ?_
  · apply le_of_mul_le_mul_right _ hq'
    linarith only [cut, moment]
  have recover {S : Finset ℕ} (hS : S ∈ T) : (D S).primeFactors = S :=
    Nat.primeFactors_prod (hpr (mem_filter.mp hS).1)
  refine sum_le_sum_of_injOn D ?_ ?_ ?_ ?_
  · intro S hS U hU heq
    exact (recover hS).symm.trans ((congrArg Nat.primeFactors heq).trans (recover hU))
  · intro d hd
    obtain ⟨S, hS, rfl⟩ := mem_image.mp hd
    have hsf := Nat.squarefree_prod_primeFactors (D S)
    rw [recover hS] at hsf
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_ne_zero hsf.ne_zero, (mem_filter.mp hS).2⟩, hsf⟩
  · intro S hS
    rw [recover hS]
  · exact fun d _ _ => hw0 d.primeFactors

end RootSieve
