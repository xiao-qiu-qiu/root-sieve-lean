import Endpoint

namespace RootSieve
open Finset

theorem loss_le (R : ∀ p : ℕ, Finset (ZMod p)) (a : ℤ) (m p : ℕ) :
    loss R a m p ≤ (R p).card * (m / p + 1) := by
  classical
  let encode (i : ℕ) := (((a + (i : ℤ) : ℤ) : ZMod p), i / p)
  have inj : Function.Injective encode := by
    intro i j h
    obtain ⟨he, hd⟩ := Prod.mk.inj h
    simp only [Int.cast_add, Int.cast_natCast, add_right_inj] at he
    have hr := congrArg ZMod.val he
    simp only [ZMod.val_natCast] at hr
    calc
      i = i % p + p * (i / p) := (Nat.mod_add_div i p).symm
      _ = j := by rw [hr, hd, Nat.mod_add_div]
  rw [← card_range (m / p + 1), ← card_product]
  apply card_le_card_of_injOn encode _ inj.injOn
  intro i hi
  obtain ⟨hs, hh⟩ := mem_filter.mp hi
  have lt := mem_range.mp (mem_filter.mp hs).1
  exact mem_product.mpr ⟨hh, mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right lt.le))⟩

theorem tail_cost {P : Finset ℕ} {k B Z : ℕ} {R : ∀ p : ℕ, Finset (ZMod p)}
    (a : ℤ) (m : ℕ) (hz : 0 < Z) (hk : P.card ≤ k) (hb : ∀ p ∈ P, (R p).card ≤ B) :
    ∑ p ∈ P.filter (fun p => Z < p), loss R a m p ≤ k * (B * (m / Z + 1)) := by
  let Q := P.filter fun p => Z < p
  calc
    _ ≤ ∑ _p ∈ Q, B * (m / Z + 1) := by
      apply sum_le_sum
      intro p hp
      obtain ⟨h, lt⟩ := mem_filter.mp hp
      exact (loss_le R a m p).trans (Nat.mul_le_mul (hb p h)
        (Nat.succ_le_succ (Nat.div_le_div_left lt.le hz)))
    _ = Q.card * (B * (m / Z + 1)) := by rw [sum_const, smul_eq_mul]
    _ ≤ _ := Nat.mul_le_mul_right _ ((card_filter_le ..).trans hk)

end RootSieve
