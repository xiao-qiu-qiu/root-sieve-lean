import CostMoment
import JacobsthalTailSplit

noncomputable section
namespace RootSieve.Square
open Real Finset Polynomial
open Jacobsthal.Square (size kept load)
open Jacobsthal.Denominator (gain)

def activeTerms (f : ℤ[X]) (S : Finset ℕ) :=
  (support S).filter fun s => lambda f S s ≠ 0

/-- The choice of moduli depends only on the root counts, before a table is specified. -/
def bigTerms (f : ℤ[X]) (ell : ℝ) (Y Q : ℕ) (S : Finset ℕ) :=
  kept (activeTerms f S) size (colourCoeff f (rootsAt f) S)
    (exp (log Y - log Q - 2 * cutCost f * ell)) (exp (gain ell / 20))

variable {f : ℤ[X]} {R : Table} {S s : Finset ℕ} {Y Q : ℕ} {a ell : ℝ}

theorem bigTerms_eq (full : Full f R) (ell : ℝ) (Y Q : ℕ) (S : Finset ℕ) :
    bigTerms f ell Y Q S = kept (activeTerms f S) size (colourCoeff f R S)
      (exp (log Y - log Q - 2 * cutCost f * ell)) (exp (gain ell / 20)) := by
  unfold bigTerms kept
  apply filter_congr
  intro s hs
  have same : (colours R s).card = (colours (rootsAt f) s).card := by
    rw [colours_card, colours_card]
    exact prod_congr rfl fun p hp => full p (pool_prime (mem_powerset.mp (mem_filter.mp hs).1 hp))
  simp only [colourCoeff, same]

theorem bigTerms_spec (full : Full f R) (hs : s ∈ bigTerms f ell Y Q S) :
    s ∈ support S ∧ lambda f S s ≠ 0 ∧ exp (log Y - log Q - 2 * cutCost f * ell) < size s ∧
    (colours R s).Nonempty ∧ |lambda f S s| * ((colours R s).card : ℝ) ≤ exp (gain ell / 20) := by
  rw [bigTerms_eq full] at hs
  obtain ⟨active, large, nz, low⟩ := mem_filter.mp hs
  rw [abs_colourCoeff] at low
  obtain ⟨inside, coeff⟩ := mem_filter.mp active
  refine ⟨inside, coeff, large, card_pos.mp (Nat.pos_of_ne_zero ?_), low⟩
  intro zero
  exact nz (by simp [colourCoeff, zero])

theorem short_moment (hf : NoFixedPrime f) (full : Full f R)
    (ext : Marked.Extension f a (cutCost f) ell Y Q S) (pos : 0 ≤ ell) (light : load S ≤ 2*ell) :
    (∑ s ∈ activeTerms f S with size s ≤ exp (log Y - log Q - 2 * cutCost f * ell),
      |colourCoeff f R S s|) ≤ exp (log Y - log Q - ell) := by
  let T := (activeTerms f S).filter fun s => size s ≤ exp (log Y - log Q - 2 * cutCost f * ell)
  have est := colour_moment hf full ext.squarefree T 1
    (exp_pos (log Y - log Q - 2 * cutCost f * ell)).le
    (fun _ hs => (mem_filter.mp (mem_filter.mp hs).1).1) (fun _ hs => (mem_filter.mp hs).2)
  simp only [pow_one] at est
  refine est.trans ?_
  rw [← exp_add, exp_le_exp, cutCost]
  have nn : 0 ≤ momentCost f 1 := by unfold momentCost; dsimp only; positivity
  linarith only [mul_le_mul_of_nonneg_left light nn, pos]

theorem heavy_moment (hf : NoFixedPrime f) (full : Full f R)
    (ext : Marked.Extension f a (cutCost f) ell Y Q S) (pos : 0 ≤ ell) (light : load S ≤ 2*ell)
    (big : 400000000 * (momentCost f 22 + 1) ≤ ell) :
    (∑ s ∈ activeTerms f S, |colourCoeff f R S s| ^ (21+1)) ≤
      exp (log Y - log Q - ell) * exp (gain ell / 20)^21 := by
  have est := colour_moment hf full ext.squarefree (activeTerms f S) 22
    (exp_pos (log Y - log Q + gain ell)).le (filter_subset _ _)
    (fun _ hs => size_bound ext (mem_filter.mp hs).2)
  refine est.trans ?_
  rw [← exp_nat_mul, ← exp_add, ← exp_add, exp_le_exp]
  have nn : 0 ≤ momentCost f 22 := by unfold momentCost; dsimp only; positivity
  unfold gain
  push_cast
  linarith only [mul_le_mul_of_nonneg_left light nn, mul_le_mul_of_nonneg_right big pos, pos]

end RootSieve.Square
