import LeastHit

namespace RootSieve
open Finset

theorem pull_hit_iff {R : Table} {b : ℤ} {p q j : ℕ} (cop : p.Coprime q) :
    hit (pull R b p) 0 q j ↔ hit R b q (p * j) := by
  refine ⟨pull_hit cop, fun h => ?_⟩
  simp only [hit, pull, ite_eq_left cop, zero_add, Int.cast_natCast, mem_image]
  refine ⟨_, h, ?_⟩
  rw [Int.cast_add, Int.cast_natCast, Nat.cast_mul, add_sub_cancel_left,
    mul_comm (p : ZMod q), mul_assoc, ZMod.coe_mul_inv_eq_one p cop, mul_one]

theorem mem_fibre_iff (R : Table) (m : ℕ) {p : ℕ} (hp : p.Prime) (x : ZMod p) (j : ℕ) :
    x.val + p * j ∈ fibre R m p x ↔
      j ∈ sift (pull R (x.val : ℤ) p) ((m + p - 1 - x.val) / p) p := by
  classical
  let : NeZero p := ⟨hp.ne_zero⟩
  have len : j < (m + p - 1 - x.val) / p ↔ x.val + p * j < m := by
    rw [← Nat.succ_le_iff, Nat.le_div_iff_mul_le hp.pos, Nat.succ_mul, mul_comm j p]
    have := hp.pos
    omega
  simp only [fibre, sift, mem_filter, mem_range, Nat.cast_add, Nat.cast_mul,
    ZMod.natCast_self, zero_mul, add_zero, ZMod.natCast_zmod_val, and_true, len]
  refine and_congr_right fun _ => forall_congr' fun q => forall_congr' fun hq =>
    forall_congr' fun lt => ?_
  rw [pull_hit_iff ((Nat.coprime_primes hp hq).mpr (ne_of_gt lt))]
  simp only [hit, zero_add, Nat.cast_add]

/-- The inverse maps are `i ↦ i / p` and `j ↦ x.val + p * j`. -/
theorem fibre_card (R : Table) (m : ℕ) {p : ℕ} (hp : p.Prime) (x : ZMod p) :
    (fibre R m p x).card =
      (sift (pull R (x.val : ℤ) p) ((m + p - 1 - x.val) / p) p).card := by
  let : NeZero p := ⟨hp.ne_zero⟩
  have recover (i : ℕ) (hi : i ∈ fibre R m p x) : x.val + p * (i / p) = i := by
    rw [← (mem_filter.mp hi).2, ZMod.val_natCast, Nat.mod_add_div]
  refine card_bij' (fun i _ => i / p) (fun j _ => x.val + p * j) ?_ ?_ recover ?_
  · intro i hi
    rw [← mem_fibre_iff R m hp x, recover i hi]
    exact hi
  · exact fun j hj => (mem_fibre_iff R m hp x j).mpr hj
  · intro j _
    rw [Nat.add_mul_div_left _ _ hp.pos, Nat.div_eq_of_lt x.val_lt, zero_add]

theorem fibre_length (m : ℕ) {p : ℕ} (hp : p.Prime) (x : ZMod p) :
    |(((m + p - 1 - x.val) / p : ℕ) : ℝ) - (m : ℝ) / p| ≤ 1 := by
  let : NeZero p := ⟨hp.ne_zero⟩
  let n := (m + p - 1 - x.val) / p
  have hp0 : 0 < (p : ℝ) := by exact_mod_cast hp.pos
  have hlow : m ≤ (n + 1) * p := by
    have h := Nat.lt_mul_div_succ (m + p - 1 - x.val) hp.pos
    have hx := x.val_lt
    unfold n
    rw [mul_comm]
    omega
  have hhigh : n * p ≤ m + p := (Nat.div_mul_le_self _ _).trans (by omega)
  have lo : (m : ℝ) ≤ ((n : ℝ) + 1) * p := by exact_mod_cast hlow
  have hi : (n : ℝ) * p ≤ (m : ℝ) + p := by exact_mod_cast hhigh
  change |(n : ℝ) - (m : ℝ) / p| ≤ 1
  rw [abs_le]
  constructor <;> field_simp <;> linarith

end RootSieve
