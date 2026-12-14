import Fibre

namespace RootSieve.Signed
open Real Finset
noncomputable section

abbrev Profile := Bool → ℝ → ℝ

def sign (upper : Bool) : ℝ := if upper then 1 else -1

def band (u v : ℝ) := (Ico ⌈exp u⌉₊ ⌈exp v⌉₊).filter Nat.Prime

def count (R : Table) (m : ℕ) (v : ℝ) := (sift R m ⌈exp v⌉₊).card

def child (R : Table) (p : ℕ) (x : ZMod p) := pull R (x.val : ℤ) p

def width (m p : ℕ) (x : ZMod p) := (m + p - 1 - x.val) / p

def cost (h : ℝ) := h ^ 2 / exp h

def weight (h : ℝ) (p : ℕ) := (h / (h - log p)) ^ 2 / p

def model (P : Profile) (i : Bool) (h v : ℝ) := h * P i (h / v)

def defect (P : Profile) (a : ℝ) (i : Bool) (R : Table) (m : ℕ) (h v : ℝ) :=
  sign i * (model P i h v - a * cost h * count R m v)

def mainError (P : Profile) (i : Bool) (R : Table) (h u v : ℝ) :=
  sign i * (model P i h v - model P i h u + ∑ p ∈ band u v,
    (R p).card * (weight h p * model P (!i) (h - log p) (log p)))

theorem mem_band {p : ℕ} {u v : ℝ} : p ∈ band u v ↔ p.Prime ∧ u ≤ log p ∧ log p < v := by
  rw [band, mem_filter, mem_Ico, and_comm]
  apply and_congr_right
  intro hp
  have pp : 0 < (p : ℝ) := by exact_mod_cast hp.pos
  rw [Nat.ceil_le, Nat.lt_ceil, le_log_iff_exp_le pp, log_lt_iff_lt_exp pp]

theorem count_band (R : Table) (m : ℕ) {u v : ℝ} (le : u ≤ v) :
    (count R m u : ℝ) = count R m v + ∑ p ∈ band u v, ∑ x ∈ R p,
      (count (child R p x) (width m p x) (log p) : ℝ) := by
  unfold count band
  rw [least_hit R m (Nat.ceil_mono (exp_le_exp.mpr le)), Nat.cast_add, Nat.cast_sum]
  congr 1
  apply sum_congr rfl
  intro p hp
  have prime := (mem_filter.mp hp).2
  rw [Nat.cast_sum, exp_log (by exact_mod_cast prime.pos), Nat.ceil_natCast]
  exact sum_congr rfl fun x _ => congrArg Nat.cast (fibre_card R m prime x)

theorem weight_cost {p : ℕ} {h : ℝ} (hp : p.Prime) (lt : log p < h) :
    weight h p * cost (h - log p) = cost h := by
  have pos : 0 < (p : ℝ) := by exact_mod_cast hp.pos
  have ne := sub_ne_zero.mpr lt.ne'
  rw [weight, cost, cost, exp_sub, exp_log pos]
  field_simp

theorem transfer (P : Profile) (a : ℝ) (i : Bool) (R : Table) (m : ℕ) {h u v : ℝ}
    (le : u ≤ v) (top : v ≤ h) :
    defect P a i R m h v = defect P a i R m h u +
      (∑ p ∈ band u v, ∑ x ∈ R p, weight h p *
        defect P a (!i) (child R p x) (width m p x) (h - log p) (log p)) +
      mainError P i R h u v := by
  have flip : sign (!i) = -sign i := by cases i <;> norm_num [sign]
  have split : (∑ p ∈ band u v, ∑ x ∈ R p, weight h p *
        defect P a (!i) (child R p x) (width m p x) (h - log p) (log p)) =
      sign i * (a * cost h * (∑ p ∈ band u v, ∑ x ∈ R p,
        (count (child R p x) (width m p x) (log p) : ℝ)) - ∑ p ∈ band u v,
          (R p).card * (weight h p * model P (!i) (h - log p) (log p))) := by
    rw [mul_sum, ← sum_sub_distrib, mul_sum]
    apply sum_congr rfl
    intro p hp
    obtain ⟨prime, _, lt⟩ := mem_band.mp hp
    rw [mul_sum, ← nsmul_eq_mul, ← sum_const, ← sum_sub_distrib, mul_sum]
    apply sum_congr rfl
    intro x _
    rw [defect, flip, ← weight_cost prime (lt.trans_le top)]
    ring
  rw [split, defect, defect, count_band R m le, mainError]
  ring

end
end RootSieve.Signed
