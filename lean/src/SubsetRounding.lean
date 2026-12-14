import SignedTransfer
import Mathlib.Data.Nat.Squarefree

namespace RootSieve.Signed
open Finset Real

theorem subset_rounding (P : Finset ℕ) (w : ℕ → ℝ) {B u : ℝ} (j : ℕ)
    (hb : 1 ≤ B) (hu : 0 ≤ u) (hp : ∀ p ∈ P, Nat.Prime p ∧ log p ≤ u)
    (hw : ∀ p ∈ P, 0 ≤ w p ∧ w p ≤ B) :
    ∑ S ∈ P.powerset with S.card ≤ j, ∏ p ∈ S, w p ≤ exp (j * u) * B ^ j := by
  let T := P.powerset.filter fun S => S.card ≤ j
  let d (S : Finset ℕ) := ∏ p ∈ S, p
  have sub {S : Finset ℕ} (h : S ∈ T) : S ⊆ P := mem_powerset.mp (mem_filter.mp h).1
  have recover {S : Finset ℕ} (h : S ∈ T) : (d S).primeFactors = S :=
    Nat.primeFactors_prod (fun p h' => (hp p (sub h h')).1)
  have bound : T.card ≤ (Icc 1 ⌊exp (j * u)⌋₊).card := by
    apply card_le_card_of_injOn d
    · intro S h
      have prim (p : ℕ) (h' : p ∈ S) := (hp p (sub h h')).1
      have pos : 0 < d S := prod_pos fun p h' => (prim p h').pos
      apply mem_Icc.mpr
      refine ⟨pos, Nat.le_floor ?_⟩
      rw [← log_le_iff_le_exp (by exact_mod_cast pos : (0 : ℝ) < d S)]
      unfold d
      rw [Nat.cast_prod, log_prod (fun p h' => Nat.cast_ne_zero.mpr (prim p h').ne_zero)]
      calc
        _ ≤ ∑ _p ∈ S, u := sum_le_sum fun p h' => (hp p (sub h h')).2
        _ ≤ _ := by
          rw [sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (mem_filter.mp h).2) hu
    · intro S h U k eq
      exact (recover h).symm.trans ((congrArg Nat.primeFactors eq).trans (recover k))
  rw [Nat.card_Icc, Nat.add_sub_cancel] at bound
  have size := (Nat.cast_le.mpr bound).trans (Nat.floor_le (exp_pos (j * u)).le)
  calc
    _ ≤ ∑ _S ∈ T, B ^ j := by
      apply sum_le_sum
      intro S h
      calc
        _ ≤ ∏ _p ∈ S, B := prod_le_prod₀ (fun p h' => (hw p (sub h h')).1)
          (fun p h' => (hw p (sub h h')).2)
        _ ≤ _ := by rw [prod_const]; exact pow_le_pow_right₀ hb (mem_filter.mp h).2
    _ ≤ _ := by rw [sum_const, nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right size (by positivity)

end RootSieve.Signed
