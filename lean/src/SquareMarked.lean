import SquareSurplus
import JacobsthalPacking

namespace RootSieve.Square
open Real Finset Polynomial
open Jacobsthal.Square (size modulus_dvd missing_dvd)
open Jacobsthal.Denominator (gain depth supply)
open Jacobsthal.Cartesian (chooseTuple factors)
noncomputable section

variable {f : ℤ[X]} {a A ell : ℝ} {Y Q : ℕ} {S s : Finset ℕ}

private theorem product_bound (ext : Marked.Extension f a A ell Y Q S)
    {d e : ℕ} (hd : d ∈ S) (he : e ∈ S) :
    (d : ℝ) * e ≤ exp (log Y - log Q + gain ell) := by
  refine (mul_le_mul (ext.upperSize d hd) (ext.upperSize e he) (Nat.cast_nonneg _)
    (exp_pos _).le).trans_eq ?_
  rw [← exp_add]
  congr 1
  ring

theorem size_bound (ext : Marked.Extension f a A ell Y Q S) (active : lambda f S s ≠ 0) :
    size s ≤ exp (log Y - log Q + gain ell) := by
  obtain ⟨d, hd, e, he, inside⟩ := lambda_support active
  have pos := Nat.mul_pos (Nat.pos_of_ne_zero (ext.squarefree d hd).ne_zero)
    (Nat.pos_of_ne_zero (ext.squarefree e he).ne_zero)
  refine le_trans ?_ (product_bound ext hd he)
  unfold size
  exact_mod_cast Nat.le_of_dvd pos (modulus_dvd inside)

/-- Above the short range every marked prime in the two source divisors survives. -/
theorem slot_count (ext : Marked.Extension f a A ell Y Q S) (active : lambda f S s ≠ 0)
    (gap : 2*A*ell ≤ 9*gain ell) (large : exp (log Y - log Q - 2*A*ell) < size s) :
    depth ell ≤ (s ∩ supply ell).card := by
  obtain ⟨d, hd, e, he, inside⟩ := lambda_support active
  have pos := Nat.mul_pos (Nat.pos_of_ne_zero (ext.squarefree d hd).ne_zero)
    (Nat.pos_of_ne_zero (ext.squarefree e he).ne_zero)
  have forced (p : ℕ) (hp : p ∈ supply ell) (divides : p ∈ d.primeFactors ∪ e.primeFactors) :
      p ∈ s := by
    by_contra miss
    obtain ⟨prime, logp, _⟩ := ext.primes p hp
    have big := (lt_log_iff_exp_lt (Nat.cast_pos.mpr prime.pos)).mp logp
    have upper : (p : ℝ) * size s ≤ (d : ℝ) * e := by
      unfold size
      exact_mod_cast Nat.le_of_dvd pos (missing_dvd inside divides miss)
    have clash := (mul_lt_mul_of_pos_left large (exp_pos (10 * gain ell))).trans
      ((mul_lt_mul_of_pos_right big ((exp_pos _).trans large)).trans_le
        (upper.trans (product_bound ext hd he)))
    rw [← exp_add, exp_lt_exp] at clash
    linarith only [gap, clash]
  let limit := exp ((log Y - log Q)/2 - A*ell)
  have either : limit < (d : ℝ) ∨ limit < (e : ℝ) := by
    by_contra! both
    have high : size s ≤ (d : ℝ) * e := by
      unfold size
      exact_mod_cast Nat.le_of_dvd pos (modulus_dvd inside)
    have clash := large.trans_le (high.trans
      (mul_le_mul both.1 both.2 (Nat.cast_nonneg _) (exp_pos _).le))
    unfold limit at clash
    rw [← exp_add, exp_lt_exp] at clash
    linarith only [clash]
  have marks (n : ℕ) (hn : n ∈ S) (big : limit < n)
      (sub : n.primeFactors ⊆ d.primeFactors ∪ e.primeFactors) :
      depth ell ≤ (s ∩ supply ell).card := by
    refine (ext.support n hn big).trans (card_le_card ?_)
    intro p hp
    obtain ⟨supplied, divides⟩ := mem_filter.mp hp
    have factor := (ext.primes p supplied).1.mem_primeFactors divides (ext.squarefree n hn).ne_zero
    exact mem_inter.mpr ⟨forced p supplied (sub factor), supplied⟩
  exact either.elim (fun h => marks d hd h subset_union_left)
    (fun h => marks e he h subset_union_right)

theorem tuple_spec (enough : depth ell ≤ (s ∩ supply ell).card) :
    Function.Injective (chooseTuple ell s) ∧ factors (chooseTuple ell s) ⊆ s ∩ supply ell := by
  obtain ⟨picks, sub, count⟩ := exists_subset_card_eq enough
  let enum : Fin (depth ell) ≃ ↥picks :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, count] : Fintype.card ↥picks = depth ell)).symm
  have possible : ∃ t : Fin (depth ell) → ℕ, Function.Injective t ∧ factors t ⊆ s ∩ supply ell := by
    refine ⟨fun i => (enum i).val, Subtype.val_injective.comp enum.injective, ?_⟩
    intro p hp
    obtain ⟨i, _, rfl⟩ := mem_image.mp hp
    exact sub (enum i).property
  rw [chooseTuple, dite_eq_left possible]
  exact possible.choose_spec

end
end RootSieve.Square
