import TwoStep
import RunTree

namespace RootSieve.Signed.Node
open Finset

def agrees (j : ℕ × ℤ) (p : ℕ) (r : ZMod p) : Prop := (j.1 : ZMod p) * r = (j.2 : ZMod p)

def excludes (S : Finset (ℕ × ℤ)) (R : Table) (X p q : ℕ) (x : ZMod p) (y : ZMod q) : Prop :=
  ∀ w : Window, ∀ j ∈ S,
    let t := Window.extend X (two R X p q x y) w
    ¬(agrees j p t.r ∧ agrees j q t.r)

variable {R : Table} {X p q : ℕ} {x : ZMod p} {y : ZMod q} {S : Finset (ℕ × ℤ)}

theorem two_offset_left (hp : p.Prime) (w : Window) :
    ((Window.extend X (two R X p q x y) w).r : ZMod p) = x := by
  let : NeZero p := ⟨hp.ne_zero⟩
  simp [Window.extend, two, next, root]

theorem two_offset_right (hq : q.Prime) (w : Window) :
    ((Window.extend X (two R X p q x y) w).r : ZMod q) =
      (x.val : ZMod q) + (p : ZMod q) * y := by
  let : NeZero q := ⟨hq.ne_zero⟩
  simp [Window.extend, two, next, root]

theorem child_card (R : Table) (x : ZMod p) (cop : p.Coprime q) :
    (child R p x q).card = (R q).card := by
  rw [child, pull, ite_eq_left cop]
  apply card_image_of_injective
  intro u v eq
  have e := congrArg (fun z : ZMod q => z * p) eq
  simpa only [mul_assoc, mul_comm (p : ZMod q)⁻¹, ZMod.coe_mul_inv_eq_one p cop,
    mul_one, sub_left_inj] using e

private theorem same_y {j : ℕ × ℤ} {z : ZMod q} (hq : q.Prime) (cop : p.Coprime q)
    (den : 0 < j.1 ∧ j.1 < q)
    (hy : agrees j q ((x.val : ZMod q) + (p : ZMod q) * y))
    (hz : agrees j q ((x.val : ZMod q) + (p : ZMod q) * z)) : y = z := by
  let : Fact q.Prime := ⟨hq⟩
  have nz : (j.1 : ZMod q) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact fun dvd => den.2.not_ge (Nat.le_of_dvd den.1 dvd)
  have eq := add_left_cancel (mul_left_cancel₀ nz (hy.trans hz.symm))
  have e := congrArg (fun r : ZMod q => r * (p : ZMod q)⁻¹) eq
  simpa only [mul_comm (p : ZMod q) y, mul_comm (p : ZMod q) z, mul_assoc,
    ZMod.coe_mul_inv_eq_one p cop, mul_one] using e

theorem colour_exclude (X : ℕ) (hp : p.Prime) (hq : q.Prime) (ne : p ≠ q)
    (den : ∀ j ∈ S, 0 < j.1 ∧ j.1 < q)
    (unique : ∀ j ∈ S, ∀ k ∈ S, agrees j p x → agrees k p x → j = k)
    (many : 2 ≤ (R q).card) :
    ∃ y ∈ child R p x q, excludes S R X p q x y := by
  classical
  have cop := (Nat.coprime_primes hp hq).mpr ne
  have card : 1 < (child R p x q).card := by rw [child_card R x cop]; exact many
  obtain ⟨y, hy, z, hz, yz⟩ := one_lt_card.mp card
  by_contra! bad
  have first := bad y hy
  have second := bad z hz
  unfold excludes at first second
  push Not at first second
  obtain ⟨w, j, hj, a, c⟩ := first
  obtain ⟨w', k, hk, a', c'⟩ := second
  rw [two_offset_left hp] at a a'
  rw [two_offset_right hq] at c c'
  have same := unique j hj k hk a a'
  subst k
  exact yz (same_y hq cop (den j hj) c c')

theorem colour_sum (X : ℕ) (hp : p.Prime) (hq : q.Prime) (ne : p ≠ q)
    (den : ∀ j ∈ S, 0 < j.1 ∧ j.1 < q)
    (unique : ∀ j ∈ S, ∀ k ∈ S, agrees j p x → agrees k p x → j = k)
    (many : 2 ≤ (R q).card) (pay : Node → ℝ) (hpay : ∀ n, 0 ≤ pay n) {δ : ℝ}
    (gain : ∀ y ∈ child R p x q, excludes S R X p q x y → δ ≤ pay (two R X p q x y)) :
    δ ≤ ∑ y ∈ child R p x q, pay (two R X p q x y) := by
  obtain ⟨y, hy, ex⟩ := colour_exclude X hp hq ne den unique many
  exact (gain y hy ex).trans (single_le_sum (fun _ _ => hpay _) hy)

end RootSieve.Signed.Node
