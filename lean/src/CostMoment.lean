import SquareMarked
import JacobsthalCoeffMoment

noncomputable section
namespace RootSieve.Square
open Real Finset Polynomial
open Jacobsthal.Square (size size_prod load omega_moment)

def colourCoeff (f : ℤ[X]) (R : Table) (S s : Finset ℕ) :=
  lambda f S s * ((colours R s).card : ℝ)

def momentCost (f : ℤ[X]) (k : ℕ) : ℝ :=
  let d := (f.natDegree : ℝ)
  (3*d)^k + 2*d*(d+1)*k

def cutCost (f : ℤ[X]) : ℝ := momentCost f 1 + 1

theorem cutCost_pos (f : ℤ[X]) : 0 < cutCost f := by
  unfold cutCost momentCost
  dsimp only
  positivity

variable {f : ℤ[X]} {R : Table} {S s : Finset ℕ}

theorem abs_colourCoeff (f : ℤ[X]) (R : Table) (S s : Finset ℕ) :
    |colourCoeff f R S s| = |lambda f S s| * ((colours R s).card : ℝ) := by
  rw [colourCoeff, abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (colours R s).card)]

private theorem colour_bound (hf : NoFixedPrime f) (full : Full f R)
    (free : ∀ d ∈ S, Squarefree d) (hs : s ∈ support S) :
    |colourCoeff f R S s| ≤ (3 * (f.natDegree : ℝ))^s.card *
      exp (2 * (f.natDegree : ℝ) * (f.natDegree + 1) * load S) := by
  let d := (f.natDegree : ℝ)
  have count : ((colours R s).card : ℝ) ≤ d^s.card := by
    rw [colours_card, Nat.cast_prod, ← prod_const]
    apply prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _)
    intro p hp
    have prime := pool_prime (mem_powerset.mp hs hp)
    rw [full p prime]
    exact Nat.cast_le.mpr (local_bounds hf prime).1
  have euler : ∏ p ∈ pool S, (1 + ratio f p) ≤ exp (d*(d+1) * load S) := by
    unfold load
    rw [mul_sum, exp_sum]
    apply prod_le_prod₀ (fun p _ => add_nonneg zero_le_one (ratio_nonneg hf p))
    intro p hp
    rw [← div_eq_mul_inv, add_comm]
    exact (add_le_add_left (ratio_bounds hf (pool_prime hp)).2 1).trans (add_one_le_exp _)
  rw [abs_colourCoeff]
  refine (mul_le_mul (lambda_bound hf free s) count (Nat.cast_nonneg _) (by positivity)).trans ?_
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (prod_nonneg (fun p _ => add_nonneg zero_le_one (ratio_nonneg hf p)))
      euler 2) (by positivity)) (by positivity)).trans_eq ?_
  rw [← exp_nat_mul, mul_pow]
  change _ = (3:ℝ)^s.card * d^s.card * exp (2 * d * (d+1) * load S)
  push_cast
  ring

/-- A moment of the full cost of a modulus, including all its possible colours. -/
theorem colour_moment (hf : NoFixedPrime f) (full : Full f R)
    (free : ∀ d ∈ S, Squarefree d) (T : Finset (Finset ℕ)) (k : ℕ) {bound : ℝ}
    (positive : 0 ≤ bound) (inside : T ⊆ support S) (small : ∀ s ∈ T, size s ≤ bound) :
    ∑ s ∈ T, |colourCoeff f R S s|^k ≤ bound * exp (momentCost f k * load S) := by
  let d := (f.natDegree : ℝ)
  have dn : 0 ≤ d := Nat.cast_nonneg _
  have omega := omega_moment (pool S) T positive (by positivity : 0 ≤ (3*d)^k)
    (fun _ hp => (pool_prime hp).pos) (fun _ hs => mem_powerset.mp (inside hs))
    (fun _ hs => by rw [← size_prod]; exact small _ hs)
  calc
    _ ≤ (∑ s ∈ T, ((3*d)^k)^s.card) * exp (2*d*(d+1)*load S)^k := by
      rw [sum_mul]
      apply sum_le_sum
      intro s hs
      refine (pow_le_pow_left₀ (abs_nonneg _) (colour_bound hf full free (inside hs)) k).trans_eq ?_
      rw [mul_pow, ← pow_mul, Nat.mul_comm, pow_mul]
    _ ≤ _ := by
      refine (mul_le_mul_of_nonneg_right omega (by positivity :
        0 ≤ exp (2*d*(d+1)*load S)^k)).trans_eq ?_
      rw [← exp_nat_mul, mul_assoc, ← exp_add]
      unfold momentCost load d Jacobsthal.Square.poolOf pool
      congr 2
      ring

end RootSieve.Square
