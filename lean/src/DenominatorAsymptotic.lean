import LogConvolution
import LogGrowth
import LogSlope
import PrimeLogAsymptotic
import QuadraticSieve

namespace RootSieve
open Finset Real Polynomial Filter

theorem sq_sum_linear {w : ℕ → ℝ} (hw : ∀ p, 0 ≤ w p) {A B : ℝ}
    (first : ∀ x : ℝ, 1 ≤ x → |(∑ p ∈ Nat.primesLE ⌊x⌋₊, w p * log p) - log x| ≤ A)
    (second : ∀ P : Finset ℕ, (∀ p ∈ P, Nat.Prime p) → ∑ p ∈ P, w p ^ 2 * log p ≤ B) :
    ∃ a D : ℝ, ∀ t : ℝ, 1 ≤ t → |sqSum w (exp t) - a * t| ≤ D := by
  let H (t : ℝ) := sqSum w (exp t)
  have hder : ∀ t : ℝ, 1 ≤ t → HasDerivWithinAt (logPrimitive w) (H t) (Set.Ici t) t :=
    fun t _ => primitive_right w t
  have hk := add_nonneg ((abs_nonneg _).trans (first 1 le_rfl))
    (show 0 ≤ B by simpa using second ∅ (by simp))
  have err := log_convolution hw first second
  have cont := (primitive_continuous w).continuousOn (s := Set.Ici 1)
  obtain ⟨C, hC⟩ := log_growth hk cont hder ((sqSum_mono hw).comp exp_monotone)
    (fun t _ => err t)
  have approx (t : ℝ) (ht : 1 ≤ t) : |t * H t - 2 * logPrimitive w t| ≤ (A+B)*C*t := by
    rw [mul_assoc]
    exact (err t).trans (mul_le_mul_of_nonneg_left (hC t ht) hk)
  obtain ⟨a, ha⟩ := log_slope cont hder approx
  exact ⟨a, _, ha⟩

theorem linear_denominator {f : ℤ[X]} (hf : NoFixedPrime f)
    (h : ∀ᶠ x : ℝ in atTop, |rootTheta f x - x| ≤ 3 * x / log x ^ (2 : ℝ)) :
    ∃ a D : ℝ, 0 < a ∧ ∀ t : ℝ, 1 ≤ t → |sqSum (ratio f) (exp t) - a * t| ≤ D := by
  let ν (p : ℕ) := (rootsAt f p).card
  have loc : ∀ p : ℕ, p.Prime → ν p ≤ f.natDegree ∧ ν p < p := fun _ hp => local_bounds hf hp
  obtain ⟨A, first⟩ := sieve_prime_log_asymptotic ν f.natDegree loc h
  obtain ⟨B, second⟩ := sieve_prime_square_bound ν f.natDegree loc
  obtain ⟨a, D, hd⟩ := sq_sum_linear (ratio_nonneg hf) first second
  have harm : RootHarmonic f := root_mertens (fun p => ν p) (fun _ => Nat.cast_nonneg _) h
  obtain ⟨b, hb, lb⟩ := denominator_lower hf harm
  refine ⟨a, D, ?_, hd⟩
  have lim : Tendsto (fun n : ℕ => log n) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨n, l, ln, large⟩ := (lb.and ((lim.eventually_ge_atTop 1).and
    (lim.eventually_gt_atTop (D/b)))).exists
  have np : 0 < (n : ℝ) := by
    by_contra! bad
    rw [le_antisymm bad (Nat.cast_nonneg _), log_zero] at ln
    norm_num at ln
  have up := (abs_le.mp (hd (log n) ln)).2
  rw [exp_log np, sqSum, Nat.floor_natCast] at up
  unfold denominator at l
  by_contra! bad
  linarith only [up, l, (div_lt_iff₀ hb).mp large, mul_nonpos_of_nonpos_of_nonneg bad
    (zero_le_one.trans ln)]

theorem quadratic_denominator : ∃ a D : ℝ, 0 < a ∧ ∀ t : ℝ, 1 ≤ t →
    |sqSum (ratio (X ^ 2 + 1)) (exp t) - a * t| ≤ D :=
  linear_denominator quadratic_admissible (quadratic_q1 2)

end RootSieve
