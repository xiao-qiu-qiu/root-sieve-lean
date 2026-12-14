import Upper
import ModFour
import Reciprocal

namespace RootSieve
open Polynomial Real Filter

theorem quadratic_harmonic : RootHarmonic (X ^ 2 + 1) :=
  root_mertens (fun p => ((rootsAt (X ^ 2 + 1) p).card : ℝ))
    (fun _ => Nat.cast_nonneg _) (quadratic_q1 2)

theorem quadratic_mass : ∃ b : ℝ, 0 < b ∧ ∀ᶠ L : ℝ in atTop,
    b ≤ ∑ p ∈ Nat.primesLE ⌊exp (0.09 * L)⌋₊ with
      2 ≤ (rootsAt (X ^ 2 + 1) p).card ∧ exp (L ^ (0.05 : ℝ)) ≤ p, (p : ℝ)⁻¹ :=
  reciprocal_of_density (fun p => 2 ≤ (rootsAt (X ^ 2 + 1) p).card)
    (by norm_num : (0 : ℝ) < 1 / 2) quadratic_density

theorem quadratic_upper : ∃ C : ℝ, 0 < C ∧ SqrtUpper (X ^ 2 + 1) C :=
  upper_of_harmonic quadratic_admissible quadratic_harmonic

theorem quadratic_of_lower {A : ℝ} (ha : 0 < A) (lower : SqrtLower (X ^ 2 + 1) A) :
    Saving (X ^ 2 + 1) :=
  saving_of_harmonic quadratic_admissible quadratic_harmonic ha lower

end RootSieve
