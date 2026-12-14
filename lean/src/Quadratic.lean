import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Data.Set.Card
import Mathlib.NumberTheory.LegendreSymbol.Basic

namespace RootSieve

open Polynomial

theorem quad_irreducible : Irreducible (X ^ 2 + 1 : Polynomial ℚ) := by
  apply irreducible_of_degree_le_three_of_not_isRoot
  · rw [← C_1, natDegree_X_pow_add_C]
    decide
  · intro x
    simp only [IsRoot, eval_add, eval_pow, eval_X, eval_one]
    exact (add_pos_of_nonneg_of_pos (sq_nonneg x) zero_lt_one).ne'

private theorem quad_roots_two : {x : ZMod 2 | x ^ 2 + 1 = 0} = {1} := by
  ext x
  exact (by decide : ∀ y : ZMod 2, y ^ 2 + 1 = 0 ↔ y = 1) x

/-- The root count includes the ramified prime 2, where the two signs coincide. -/
theorem quad_root_count (p : ℕ) [Fact p.Prime] :
    {x : ZMod p | x ^ 2 + 1 = 0}.ncard =
      if p = 2 then 1 else if p % 4 = 1 then 2 else 0 := by
  by_cases hp : p = 2
  · subst p
    rw [quad_roots_two, Set.ncard_singleton, ite_eq_left rfl]
  rw [ite_eq_right hp]
  have hodd := (Nat.Prime.mod_two_eq_one_iff_ne_two (Fact.out : p.Prime)).mpr hp
  by_cases hmod : p % 4 = 1
  · rw [ite_eq_left hmod]
    obtain ⟨r, hr⟩ := (ZMod.exists_sq_eq_neg_one_iff (p := p)).mpr (by omega)
    have hr2 : r ^ 2 = -1 := (pow_two r).trans hr.symm
    have roots : {x : ZMod p | x ^ 2 + 1 = 0} = {r, -r} := by
      ext x
      rw [Set.mem_ofPred_eq, add_eq_zero_iff_eq_neg, ← hr2, sq_eq_sq_iff_eq_or_eq_neg,
        Set.mem_insert_iff, Set.mem_singleton_iff]
    rw [roots]
    apply Set.ncard_pair
    intro h
    rcases (ZMod.neg_eq_self_iff r).mp h.symm with hzero | heven
    · simp [hzero] at hr2
    · omega
  · rw [ite_eq_right hmod]
    have roots : {x : ZMod p | x ^ 2 + 1 = 0} = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      intro x hx
      have := ZMod.mod_four_ne_three_of_sq_eq_neg_one (y := x) (add_eq_zero_iff_eq_neg.mp hx)
      omega
    rw [roots, Set.ncard_empty]

end RootSieve
