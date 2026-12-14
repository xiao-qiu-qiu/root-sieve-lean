import CurveList

namespace RootSieve
open Real Polynomial Signed

theorem saving_of_distribution {f : ℤ[X]} (hf : NoFixedPrime f)
    (q1 : BandQ1 (fun p => (rootsAt f p).card)) (dense : DenseChoices f) : Saving f := by
  apply Window.saving_of_curves hf q1 dense
  intro a D K C c ha hk _ hc _ asym ctrl
  exact Lines.curves hf q1 ha hk hc asym ctrl

theorem quadratic_saving : Saving (X ^ 2 + 1) :=
  saving_of_distribution quadratic_admissible quadratic_bandQ1 quadratic_dense

/-- Arbitrary sets of residues, including translates of the actual roots of T²+1. -/
theorem quadratic_cover :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ k : ℕ, 3 ≤ k → ∀ m : ℕ, ∀ P : Finset ℕ,
      ∀ R : (p : ℕ) → Finset (ZMod p), ∀ b : ℤ, P.card ≤ k →
      (∀ p ∈ P, p.Prime ∧ (R p).card ≤ (if p = 2 then 1 else if p % 4 = 1 then 2 else 0)) →
      (∀ i : ℕ, i < m → ∃ p ∈ P, ((b + (i : ℤ) : ℤ) : ZMod p) ∈ R p) →
      (m : ℝ) ≤ C * k ^ 2 * exp (-c * log (log k) ^ 2) := by
  obtain ⟨c, C, hc, hC, h⟩ := quadratic_saving
  refine ⟨c, C, hc, hC, ?_⟩
  intro k hk m P R b size valid covered
  refine (Nat.cast_le.mpr ((greatest quadratic_admissible k).2 ?_)).trans (h k hk)
  refine ⟨P, R, b, size, ?_, covered⟩
  intro p hp
  obtain ⟨pr, bound⟩ := valid p hp
  exact ⟨pr, by rw [quadratic_local p pr]; exact bound⟩

theorem quadratic_values :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ k : ℕ, 3 ≤ k → ∀ m : ℕ, ∀ P : Finset ℕ,
      ∀ b : ℤ, P.card ≤ k → (∀ p ∈ P, p.Prime) →
      (∀ i : ℕ, i < m → ∃ p ∈ P, (p : ℤ) ∣ (b + (i : ℤ)) ^ 2 + 1) →
      (m : ℝ) ≤ C * k ^ 2 * exp (-c * log (log k) ^ 2) := by
  obtain ⟨c, C, hc, hC, h⟩ := quadratic_saving
  refine ⟨c, C, hc, hC, ?_⟩
  intro k hk m P b size valid covered
  refine (Nat.cast_le.mpr (actual_le quadratic_admissible P b size valid ?_)).trans (h k hk)
  simpa only [eval_add, eval_pow, eval_X, eval_one] using covered

end RootSieve
