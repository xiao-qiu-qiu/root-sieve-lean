import SquareBound
import Fibre
import JacobsthalIntersection
import Mathlib.Data.Fintype.BigOperators

namespace RootSieve.Square
open Finset Polynomial
open scoped Classical
noncomputable section

abbrev Colour (s : Finset ℕ) := ∀ p ∈ s, ZMod p

def colours (R : Table) (s : Finset ℕ) : Finset (Colour s) := s.pi R

def pattern (s : Finset ℕ) (i : ℕ) : Colour s := fun p _ => (i : ZMod p)

def slot (Y q : ℕ) (c : ZMod q) := (range Y).filter fun i : ℕ => (i : ZMod q) = c

def discrepancy (Y q : ℕ) (c : ZMod q) (s : Finset ℕ) (σ : Colour s) :=
  (((slot Y q c).filter fun i => pattern s i = σ).card : ℝ) -
    ((Y : ℝ) / q) / (∏ p ∈ s, (p : ℝ))

def signal (f : ℤ[X]) (chosen : Finset ℕ) (R : Table) (Y q : ℕ) (c : ZMod q) :=
  ∑ s ∈ support chosen, ∑ σ ∈ colours R s, lambda f chosen s * discrepancy Y q c s σ

theorem colours_card (R : Table) (s : Finset ℕ) :
    (colours R s).card = ∏ p ∈ s, (R p).card := Finset.card_pi _ _

theorem indicator_colours (R : Table) (s : Finset ℕ) (i : ℕ) :
    indicator R i s = ∑ σ ∈ colours R s, if pattern s i = σ then (1 : ℝ) else 0 := by
  have eq : (∀ p ∈ s, hit R 0 p i) ↔ pattern s i ∈ colours R s := by
    simp only [colours, mem_pi, pattern, hit, zero_add, Int.cast_natCast]
  simp [indicator, eq]

private theorem residue_iff {p : ℕ} (hp : p.Prime) (i : ℕ) (x : ZMod p) :
    i % p = x.val % p ↔ (i : ZMod p) = x := by
  let : NeZero p := ⟨hp.ne_zero⟩
  rw [Nat.mod_eq_of_lt (ZMod.val_lt x), ← ZMod.val_natCast, (ZMod.val_injective p).eq_iff]

theorem discrepancy_bound (Y : ℕ) {q : ℕ} (hq : q.Prime) (c : ZMod q)
    {s : Finset ℕ} (primes : ∀ p ∈ s, Nat.Prime p) (fresh : q ∉ s) (σ : Colour s) :
    |discrepancy Y q c s σ| ≤ 1 := by
  let residue (p : ℕ) := if hp : p ∈ s then (σ p hp).val else c.val
  have valid : ∀ p ∈ insert q s, Nat.Prime p := by
    rw [forall_mem_insert]
    exact ⟨hq, primes⟩
  have eq : ((range Y).filter fun i => ∀ p ∈ insert q s, i % p = residue p % p) =
      (slot Y q c).filter fun i => pattern s i = σ := by
    ext i
    have common : (∀ p ∈ s, i % p = residue p % p) ↔ pattern s i = σ := by
      rw [funext_iff]
      apply forall_congr'
      intro p
      rw [funext_iff]
      exact forall_congr' fun hp => by
        rw [show residue p = (σ p hp).val from dite_eq_left hp, residue_iff (primes p hp)]
        rfl
    simp only [slot, mem_filter, forall_mem_insert, common, and_assoc,
      show residue q = c.val from dite_eq_right fresh, residue_iff hq]
  have bound := Jacobsthal.Signed.intersection_bound (insert q s) residue Y valid
  rw [eq, prod_insert fresh, div_mul_eq_div_div] at bound
  exact bound

theorem sum_discrepancy (R : Table) (Y q : ℕ) (c : ZMod q) (s : Finset ℕ) :
    (∑ σ ∈ colours R s, discrepancy Y q c s σ) =
      (∑ i ∈ slot Y q c, indicator R i s) - ((Y : ℝ) / q) * ∏ p ∈ s, ((R p).card : ℝ) / p := by
  unfold discrepancy
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, colours_card, Nat.cast_prod,
    prod_div_distrib]
  congr 1
  · simp_rw [indicator_colours]
    rw [sum_comm (s := slot Y q c)]
    exact sum_congr rfl fun σ _ => by rw [sum_boole]
  · ring

variable {f : ℤ[X]} {chosen : Finset ℕ} {R : Table}

theorem signal_eq (hf : NoFixedPrime f) (free : ∀ d ∈ chosen, Squarefree d)
    (full : Full f R) (Y q : ℕ) (c : ZMod q) :
    signal f chosen R Y q c =
      (∑ i ∈ slot Y q c, G f chosen R i ^ 2) - ((Y : ℝ) / q) * H0 f chosen := by
  unfold signal
  simp_rw [← mul_sum, sum_discrepancy, mul_sub]
  rw [sum_sub_distrib, ← square_average_table hf free full, mul_sum]
  congr 1
  · simp_rw [square_expand, mul_sum]
    rw [sum_comm]
  · exact sum_congr rfl fun s _ => by ring

theorem pool_lt {q : ℕ} (small : ∀ d ∈ chosen, d < q) {p : ℕ} (hp : p ∈ pool chosen) :
    p < q := by
  obtain ⟨d, hd, hpd⟩ := mem_biUnion.mp hp
  exact (Nat.le_of_mem_primeFactors hpd).trans_lt (small d hd)

theorem surplus_le (hf : NoFixedPrime f) (free : ∀ d ∈ chosen, Squarefree d)
    (full : Full f R) (Y q : ℕ) (c : ZMod q) (small : ∀ d ∈ chosen, d < q) :
    H0 f chosen ^ 2 * (fibre R Y q c).card - ((Y : ℝ) / q) * H0 f chosen ≤
      signal f chosen R Y q c := by
  rw [signal_eq hf free full]
  refine sub_le_sub ?_ le_rfl
  have sub : fibre R Y q c ⊆ slot Y q c := by
    intro i hi
    obtain ⟨hi, hiq⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨(mem_filter.mp hi).1, hiq⟩
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => sq_nonneg (G f chosen R i)))
  have const (i : ℕ) (hi : i ∈ fibre R Y q c) : G f chosen R i ^ 2 = H0 f chosen ^ 2 := by
    have avoid := (mem_filter.mp (mem_filter.mp hi).1).2
    rw [survivor f chosen R i (fun p hp => avoid p (pool_prime hp) (pool_lt small hp))]
  rw [sum_congr rfl const, sum_const, nsmul_eq_mul, mul_comm]

end
end RootSieve.Square
