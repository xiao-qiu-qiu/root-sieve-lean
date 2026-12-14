import Tail

namespace RootSieve
open Finset Polynomial

abbrev Table := ∀ q : ℕ, Finset (ZMod q)

def Full (f : ℤ[X]) (R : Table) : Prop :=
  ∀ q : ℕ, Nat.Prime q → (R q).card = (rootsAt f q).card

noncomputable def pull (R : Table) (b : ℤ) (p : ℕ) : Table := fun q =>
  if p.Coprime q then (R q).image (fun x => (x - b) * (p : ZMod q)⁻¹) else R q

theorem pull_full {f : ℤ[X]} {R : Table} (h : Full f R) (b : ℤ) (p : ℕ) :
    Full f (pull R b p) := by
  intro q hq
  rw [← h q hq, pull]
  split
  · rename_i cop
    apply card_image_of_injective
    intro x y eq
    have e := congrArg (fun z : ZMod q => z * p) eq
    simp only [mul_assoc, mul_comm (p : ZMod q)⁻¹, ZMod.coe_mul_inv_eq_one p cop,
      mul_one, sub_left_inj] at e
    exact e
  · rfl

theorem pull_hit {R : Table} {b : ℤ} {p q j : ℕ} (cop : p.Coprime q)
    (h : hit (pull R b p) 0 q j) : hit R b q (p * j) := by
  simp only [hit, pull, ite_eq_left cop, zero_add, Int.cast_natCast, mem_image] at h
  obtain ⟨x, hx, eq⟩ := h
  have e := congrArg (fun z : ZMod q => z * p) eq
  simp only [mul_assoc, mul_comm (p : ZMod q)⁻¹, ZMod.coe_mul_inv_eq_one p cop, mul_one] at e
  rw [hit, Int.cast_add, Int.cast_natCast, Nat.cast_mul, mul_comm (p : ZMod q),
    ← e, add_sub_cancel]
  exact hx

theorem compress_position {R : Table} {a : ℤ} {m p i : ℕ} (hp : p.Prime)
    (hm : 2 ≤ m) (large : m ≤ p ^ 2) (hi : i ∈ survivors R a m) :
    i / p ∈ survivors (pull R (a + ↑(i % p)) p) 0 (m / p + 1) := by
  classical
  obtain ⟨lt, free⟩ := mem_filter.mp hi
  have small : m / p + 1 ≤ m := by
    have h := Nat.div_mul_le_self m p
    have h' := Nat.mul_le_mul_left (m / p) hp.two_le
    omega
  refine mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le
    (Nat.div_le_div_right (mem_range.mp lt).le)), ?_⟩
  intro q hq sq h
  have qlt := sq.trans_le small
  have ne : p ≠ q := by rintro rfl; omega
  have orig := pull_hit ((Nat.coprime_primes hp hq).mpr ne) h
  apply free q hq qlt
  simpa only [hit, add_assoc, ← Nat.cast_add, Nat.mod_add_div] using orig

theorem compress_loss {f : ℤ[X]} {R : Table} {a : ℤ} {m p : ℕ} {U : ℝ}
    (full : Full f R) (hp : p.Prime) (hm : 2 ≤ m) (large : m ≤ p ^ 2)
    (upper : ∀ T : Table, Full f T → ((survivors T 0 (m / p + 1)).card : ℝ) ≤ U) :
    (loss R a m p : ℝ) ≤ (R p).card * U := by
  classical
  let offsets := (R p).image (fun x => (x - (a : ZMod p)).val)
  let row (r : ℕ) := ((survivors R a m).filter (hit R a p)).filter (fun i => i % p = r)
  have sub : (survivors R a m).filter (hit R a p) ⊆ offsets.biUnion row := by
    intro i hi
    refine mem_biUnion.mpr ⟨i % p, mem_image.mpr ⟨_, (mem_filter.mp hi).2, ?_⟩,
      mem_filter.mpr ⟨hi, rfl⟩⟩
    rw [Int.cast_add, Int.cast_natCast, add_sub_cancel_left, ZMod.val_natCast]
  have row_le (r : ℕ) : ((row r).card : ℝ) ≤ U := by
    apply le_trans _ (upper _ (pull_full full (a + ↑r) p))
    norm_cast
    apply card_le_card_of_injOn (fun i => i / p)
    · intro i hi
      obtain ⟨hs, rfl⟩ := mem_filter.mp hi
      exact compress_position hp hm large (mem_filter.mp hs).1
    · intro i hi j hj he
      have hr := (mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm
      exact (Nat.mod_add_div i p).symm.trans (by rw [hr, show i / p = j / p from he, Nat.mod_add_div])
  have nonneg : 0 ≤ U := le_trans (Nat.cast_nonneg _) (upper R full)
  calc
    _ ≤ ((∑ r ∈ offsets, (row r).card : ℕ) : ℝ) :=
      Nat.cast_le.mpr ((card_le_card sub).trans card_biUnion_le)
    _ ≤ ∑ _r ∈ offsets, U := by rw [Nat.cast_sum]; exact sum_le_sum fun r _ => row_le r
    _ = offsets.card * U := by rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr card_image_le) nonneg

end RootSieve
