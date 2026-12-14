import Boundary
import CubeEndpoint
import DenominatorAsymptotic

namespace RootSieve
open Signed Real Filter Polynomial

theorem band_theta {f : ℤ[X]} (q1 : BandQ1 (fun p => (rootsAt f p).card)) :
    ∀ᶠ x : ℝ in atTop, |rootTheta f x - x| ≤ 3 * x / log x ^ (2 : ℝ) := by
  obtain ⟨C, _, est⟩ := q1 3
  filter_upwards [est, tendsto_log_atTop.eventually_ge_atTop C, eventually_gt_atTop (1 : ℝ)]
    with x e h hx
  apply e.trans
  have hp := zero_lt_one.trans hx
  have lp := log_pos hx
  rw [rpow_two]
  field_simp
  linarith

theorem saving_of_cube {f : ℤ[X]} (hf : NoFixedPrime f)
    (q1 : BandQ1 (fun p => (rootsAt f p).card)) {a D : ℝ} (ha : 0 < a)
    (asym : ∀ t : ℝ, 1 ≤ t → |sqSum (ratio f) (exp t) - a * t| ≤ D)
    (gain : CubeGain f a) : Saving f := by
  obtain ⟨A, hA, lower⟩ := sqrt_of_cube hf q1 ha (boundary hf q1 ha asym) gain
  have harm : RootHarmonic f := root_mertens (fun p => ((rootsAt f p).card : ℝ))
    (fun _ => Nat.cast_nonneg _) (band_theta q1)
  exact saving_of_harmonic hf harm hA lower

theorem quadratic_boundary : ∃ a K : ℝ, 0 < a ∧ 0 < K ∧
    (∀ᶠ h : ℝ in atTop, ∀ (R : Table) (m : ℕ) (i : Bool) (v : ℝ),
      Full (X ^ 2 + 1) R → RealFrame m h → bottom h ≤ v → v ≤ h →
      -(K * exp (-1.01 * max (h / v) 3)) ≤ defect profile a i R m h v) ∧
    (CubeGain (X ^ 2 + 1) a → Saving (X ^ 2 + 1)) := by
  obtain ⟨a, _, ha, asym⟩ := quadratic_denominator
  obtain ⟨K, hk, q5⟩ := boundary quadratic_admissible quadratic_bandQ1 ha asym
  exact ⟨a, K, ha, hk, q5, saving_of_cube quadratic_admissible quadratic_bandQ1 ha asym⟩

end RootSieve
