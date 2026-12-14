import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.ZMod.Basic

namespace RootSieve

open Finset

private theorem offset_mem {a : ℤ} {p i : ℕ} {S : Finset (ZMod p)}
    (hi : i < p) (h : ((a + (i : ℤ) : ℤ) : ZMod p) ∈ S) :
    i ∈ S.image (fun x => (x - (a : ZMod p)).val) := by
  refine mem_image.mpr ⟨_, h, ?_⟩
  rw [Int.cast_add, Int.cast_natCast, add_sub_cancel_left, ZMod.val_natCast_of_lt hi]

-- Each large modulus accounts for at most B of the first k * B + 1 positions.
private theorem exists_small_modulus {B k X : ℕ} {P : Finset ℕ}
    {R : ∀ p : ℕ, Finset (ZMod p)} {a : ℤ}
    (hcard : P.card ≤ k) (hsize : ∀ p ∈ P, (R p).card ≤ B)
    (hcover : ∀ i : ℕ, i < X → ∃ p ∈ P, ((a + (i : ℤ) : ℤ) : ZMod p) ∈ R p)
    (hX : k * B < X) : ∃ p ∈ P, p ≤ k * B := by
  let offsets := fun p : ℕ => (R p).image (fun x => (x - (a : ZMod p)).val)
  have hc : (P.biUnion offsets).card < (range (k * B + 1)).card := by
    rw [card_range]
    apply Nat.lt_succ_of_le
    exact (card_biUnion_le_card_mul P offsets B fun p hp =>
      card_image_le.trans (hsize p hp)).trans (Nat.mul_le_mul_right B hcard)
  obtain ⟨i, hi, hmiss⟩ := exists_mem_notMem_of_card_lt_card hc
  have hle := Nat.le_of_lt_succ (mem_range.mp hi)
  obtain ⟨p, hp, h⟩ := hcover i (hle.trans_lt hX)
  refine ⟨p, hp, le_of_not_gt fun hlarge => hmiss ?_⟩
  exact mem_biUnion.mpr ⟨p, hp, offset_mem (hle.trans_lt hlarge) h⟩

/-- With at most `k` primes and at most `B` forbidden classes per prime,
any fully covered interval has bounded length, uniformly in its starting point. -/
theorem finite_cover (B k : ℕ) : ∃ M : ℕ, ∀ (P : Finset ℕ)
    (R : ∀ p : ℕ, Finset (ZMod p)) (a : ℤ) (X : ℕ), P.card ≤ k →
    (∀ p ∈ P, Nat.Prime p ∧ (R p).card ≤ B ∧ (R p).card < p) →
    (∀ i : ℕ, i < X → ∃ p ∈ P, ((a + (i : ℤ) : ℤ) : ZMod p) ∈ R p) → X ≤ M := by
  induction k with
  | zero =>
    refine ⟨0, ?_⟩
    intro P R a X hcard _ hcover
    apply le_of_not_gt
    intro hX
    obtain ⟨p, hp, _⟩ := hcover 0 hX
    exact (not_lt_of_ge hcard) (card_pos.mpr ⟨p, hp⟩)
  | succ k ih =>
    obtain ⟨M, hM⟩ := ih
    refine ⟨(k + 1) * B * (M + 1), ?_⟩
    intro P R a X hcard hR hcover
    apply le_of_not_gt
    intro hX
    have hlong : (k + 1) * B < X := by
      rw [Nat.mul_succ] at hX
      omega
    obtain ⟨p, hp, hsmall⟩ := exists_small_modulus hcard
      (fun q hq => (hR q hq).2.1) hcover hlong
    -- Choose a progression of step p avoiding all classes of R p.
    have hgap : ((R p).image (fun x => (x - (a : ZMod p)).val)).card < (range p).card := by
      rw [card_range]
      exact card_image_le.trans_lt (hR p hp).2.2
    obtain ⟨r, hr, hfree⟩ := exists_mem_notMem_of_card_lt_card hgap
    have hrp := mem_range.mp hr
    let S := fun q : ℕ => (R q).image (fun x => (x - ((a : ZMod q) + r)) * (p : ZMod q)⁻¹)
    apply Nat.not_succ_le_self M
    apply hM (P.erase p) S 0 (M + 1)
    · exact Nat.le_of_lt_succ ((card_erase_lt_of_mem hp).trans_le hcard)
    · intro q hq
      obtain ⟨hqprime, hB, hlt⟩ := hR q (mem_erase.mp hq).2
      exact ⟨hqprime, card_image_le.trans hB, card_image_le.trans_lt hlt⟩
    · intro j hj
      have hpos : r + p * j < X := by
        calc
          r + p * j < p * (j + 1) := by rw [Nat.mul_succ]; omega
          _ ≤ (k + 1) * B * (M + 1) := Nat.mul_le_mul hsmall hj
          _ < X := hX
      obtain ⟨q, hq, hhit⟩ := hcover (r + p * j) hpos
      have hne : q ≠ p := by
        intro heq
        subst q
        apply hfree
        apply offset_mem hrp
        simpa only [Int.cast_add, Int.cast_mul, Int.cast_natCast, Nat.cast_add, Nat.cast_mul,
          ZMod.natCast_self, zero_mul, add_zero] using hhit
      have hcop := (Nat.coprime_primes (hR p hp).1 (hR q hq).1).mpr hne.symm
      refine ⟨q, mem_erase.mpr ⟨hne, hq⟩, mem_image.mpr ⟨_, hhit, ?_⟩⟩
      rw [zero_add, Int.cast_natCast, Int.cast_add, Int.cast_natCast, Nat.cast_add,
        Nat.cast_mul, ← add_assoc, add_sub_cancel_left, mul_comm (p : ZMod q),
        mul_assoc, ZMod.coe_mul_inv_eq_one p hcop, mul_one]

end RootSieve
