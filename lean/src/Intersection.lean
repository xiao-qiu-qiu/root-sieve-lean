import Compress
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.Data.Fintype.BigOperators

namespace RootSieve
open Finset

private theorem residue_error (m : ℕ) {d : ℕ} (hd : 0 < d) (x : ZMod d) :
    |(((range m).filter fun i : ℕ => (i : ZMod d) = x).card : ℝ) - (m : ℝ) / d| ≤ 1 := by
  let : NeZero d := ⟨hd.ne'⟩
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  let y := ((m : ℝ) - x.val) / d
  have hj (j : ℕ) : j ∈ range ⌈y⌉₊ ↔ x.val + d * j < m := by
    unfold y
    rw [mem_range, Nat.lt_ceil, lt_div_iff₀ hd', lt_sub_iff_add_lt,
      mul_comm, add_comm]
    exact_mod_cast Iff.rfl
  have recover (i : ℕ) (hi : i ∈ (range m).filter fun i : ℕ => (i : ZMod d) = x) :
      x.val + d * (i / d) = i := by
    rw [← (mem_filter.mp hi).2, ZMod.val_natCast, Nat.mod_add_div]
  have card : ((range m).filter fun i : ℕ => (i : ZMod d) = x).card = (range ⌈y⌉₊).card := by
    refine card_bij' (fun i _ => i / d) (fun j _ => x.val + d * j) ?_ ?_ recover ?_
    · intro i hi
      rw [hj, recover i hi]
      exact mem_range.mp (mem_filter.mp hi).1
    · intro j h
      exact mem_filter.mpr ⟨mem_range.mpr ((hj j).mp h), by simp⟩
    · intro j _
      rw [Nat.add_mul_div_left _ _ hd, Nat.div_eq_of_lt x.val_lt, zero_add]
  rw [card, card_range, abs_le]
  constructor
  · have hx : (x.val : ℝ) / d < 1 := (div_lt_one hd').mpr (by exact_mod_cast x.val_lt)
    have hy := Nat.le_ceil y
    unfold y at hy ⊢
    rw [sub_div] at hy ⊢
    linarith only [hx, hy]
  · have hle : y ≤ (m : ℝ) / d :=
      div_le_div_of_nonneg_right (sub_le_self _ (Nat.cast_nonneg _)) hd'.le
    have hcast : (⌈y⌉₊ : ℝ) ≤ ⌈(m : ℝ) / d⌉₊ := Nat.cast_le.mpr (Nat.ceil_mono hle)
    linarith only [hcast, Nat.ceil_lt_add_one (by positivity : 0 ≤ (m : ℝ) / d)]

open scoped Classical in
theorem intersection (R : Table) (P : Finset ℕ) (m : ℕ) (hp : ∀ p ∈ P, Nat.Prime p) :
    |(((range m).filter fun i => ∀ p ∈ P, hit R 0 p i).card : ℝ) -
      m * (∏ p ∈ P, (R p).card / (p : ℝ))| ≤ ∏ p ∈ P, ((R p).card : ℝ) := by
  classical
  let d := ∏ p : P, (p : ℕ)
  have hd : 0 < d := prod_pos fun p _ => (hp p p.property).pos
  let e := ZMod.prodEquivPi (fun p : P => (p : ℕ))
    (fun p q h => (Nat.coprime_primes (hp p p.property) (hp q q.property)).mpr
      (fun he => h (Subtype.ext he)))
  let T := Fintype.piFinset (fun p : P => R p)
  have hT : (T.card : ℝ) = ∏ p ∈ P, ((R p).card : ℝ) := by
    unfold T
    rw [Fintype.card_piFinset, Nat.cast_prod]
    exact prod_attach P (fun p => ((R p).card : ℝ))
  have hdcast : (d : ℝ) = ∏ p ∈ P, (p : ℝ) := by
    unfold d
    rw [Nat.cast_prod]
    exact prod_attach P (fun p => (p : ℝ))
  have hits : ((range m).filter fun i => ∀ p ∈ P, hit R 0 p i) =
      (range m).filter (fun i : ℕ => e (i : ZMod d) ∈ T) := by
    ext i
    simp only [mem_filter, T, Fintype.mem_piFinset, map_natCast, Pi.natCast_apply,
      hit, zero_add, Int.cast_natCast, Subtype.forall]
  rw [hits, ← sum_card_fiberwise_eq_card_filter, Nat.cast_sum, prod_div_distrib,
    ← hdcast, ← hT, show (m : ℝ) * (T.card / (d : ℝ)) = ∑ _x ∈ T, (m : ℝ) / d by
      rw [sum_const, nsmul_eq_mul]; ring, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _x ∈ T, (1 : ℝ) := by
      refine sum_le_sum fun x _ => ?_
      simp_rw [← RingEquiv.eq_symm_apply]
      exact residue_error m hd (e.symm x)
    _ = _ := by simp

end RootSieve
