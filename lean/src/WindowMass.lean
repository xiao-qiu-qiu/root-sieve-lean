import PrimeMass

namespace RootSieve
open Finset Real

/-- Reciprocal mass in the middle window from √m to Z. -/
theorem window_mass : ∃ D : ℝ, 0 < D ∧ ∀ (P : Finset ℕ) (m Z : ℕ) (L t c : ℝ),
    2 ≤ L → 1 ≤ t → 0 < c → 1 ≤ Z → 2 ≤ m → L ≤ log m →
    2 * L - c * t ^ 2 ≤ log m → log Z ≤ L + 3 * t →
    (∀ p ∈ P, Nat.Prime p ∧ m ≤ p ^ 2 ∧ p ≤ Z) →
    ∑ p ∈ P, (p : ℝ)⁻¹ ≤ D * (1 + 3 * t + c * t ^ 2) / L := by
  obtain ⟨C, hC, hmass⟩ := prime_mass
  refine ⟨2 * C, by positivity, ?_⟩
  intro P m Z L t c hL ht hc _hZ hm hlogm hmLower hZUpper hP
  have hL0 : 0 < L := by linarith
  have ht0 : 0 < t := by linarith
  rcases P.eq_empty_or_nonempty with rfl | ⟨q, hq⟩
  · rw [sum_empty]
    positivity
  have hwindow : ∀ p ∈ P, Nat.Prime p ∧ √(m : ℝ) ≤ p ∧ (p : ℝ) ≤ Z := by
    intro p hp
    obtain ⟨hprime, hmp, hpZ⟩ := hP p hp
    exact ⟨hprime, sqrt_le_iff.mpr ⟨by positivity, by exact_mod_cast hmp⟩,
      by exact_mod_cast hpZ⟩
  have hroot : 1 < √(m : ℝ) := one_lt_sqrt_two.trans_le (sqrt_le_sqrt (by exact_mod_cast hm))
  have hbounds := hwindow q hq
  refine (hmass P _ _ hroot (hbounds.2.1.trans hbounds.2.2) hwindow).trans ?_
  rw [log_sqrt (by positivity)]
  calc
    _ ≤ C * (1 + 3 * t + c * t ^ 2) / (L / 2) := by
      apply div_le_div₀ (by positivity) _ (by positivity) (by linarith)
      apply mul_le_mul_of_nonneg_left _ hC.le
      linarith [show 0 ≤ c * t ^ 2 by positivity]
    _ = _ := by ring

end RootSieve
