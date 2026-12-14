import RootSaving
import PrimeIdeals

namespace RootSieve
open Real Polynomial

theorem polynomial_goal : PolynomialGoal := by
  intro f irr deg hf
  obtain ⟨q1, dense⟩ := polynomial_distribution irr deg
  exact saving_of_distribution hf q1 dense

theorem polynomial_saving (f : ℤ[X]) (irr : Irreducible (f.map (Int.castRingHom ℚ)))
    (deg : 2 ≤ f.natDegree) (hf : ∀ p : ℕ, p.Prime → ∃ n : ℤ, ¬ (p : ℤ) ∣ f.eval n) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ k : ℕ, 3 ≤ k →
      IsGreatest (lengths f k) (H f k) ∧
      (H f k : ℝ) ≤ C * k ^ 2 * exp (-c * log (log k) ^ 2) := by
  obtain ⟨c, C, hc, hC, bound⟩ := polynomial_goal f irr deg hf
  exact ⟨c, C, hc, hC, fun k hk => ⟨greatest hf k, bound k hk⟩⟩

/-- At each selected prime the arbitrary set of classes has size at most the number
of distinct roots. All choices of primes, classes and integer endpoints are uniform. -/
theorem polynomial_cover (f : ℤ[X]) (irr : Irreducible (f.map (Int.castRingHom ℚ)))
    (deg : 2 ≤ f.natDegree) (hf : ∀ p : ℕ, p.Prime → ∃ n : ℤ, ¬ (p : ℤ) ∣ f.eval n) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ k : ℕ, 3 ≤ k → ∀ m : ℕ, ∀ P : Finset ℕ,
      ∀ R : (p : ℕ) → Finset (ZMod p), ∀ b : ℤ, P.card ≤ k →
      (∀ p ∈ P, p.Prime ∧ (R p).card ≤
        Set.ncard {x : ZMod p | (f.map (Int.castRingHom (ZMod p))).eval x = 0}) →
      (∀ i : ℕ, i < m → ∃ p ∈ P, ((b + (i : ℤ) : ℤ) : ZMod p) ∈ R p) →
      (m : ℝ) ≤ C * k ^ 2 * exp (-c * log (log k) ^ 2) := by
  obtain ⟨c, C, hc, hC, bound⟩ := polynomial_saving f irr deg hf
  refine ⟨c, C, hc, hC, ?_⟩
  intro k hk m P R b size valid covered
  obtain ⟨maximum, upper⟩ := bound k hk
  refine (Nat.cast_le.mpr (maximum.2 ⟨P, R, b, size, ?_, covered⟩)).trans upper
  intro p hp
  obtain ⟨prime, count⟩ := valid p hp
  have eq : (rootsAt f p : Set (ZMod p)) =
      {x : ZMod p | (f.map (Int.castRingHom (ZMod p))).eval x = 0} :=
    Set.ext fun x => mem_rootsAt f prime x
  rw [← eq, Set.ncard_coe_finset] at count
  exact ⟨prime, count⟩

theorem polynomial_values (f : ℤ[X]) (irr : Irreducible (f.map (Int.castRingHom ℚ)))
    (deg : 2 ≤ f.natDegree) (hf : ∀ p : ℕ, p.Prime → ∃ n : ℤ, ¬ (p : ℤ) ∣ f.eval n) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ k : ℕ, 3 ≤ k → ∀ m : ℕ, ∀ P : Finset ℕ,
      ∀ b : ℤ, P.card ≤ k → (∀ p ∈ P, p.Prime) →
      (∀ i : ℕ, i < m → ∃ p ∈ P, (p : ℤ) ∣ f.eval (b + i)) →
      (m : ℝ) ≤ C * k ^ 2 * exp (-c * log (log k) ^ 2) := by
  obtain ⟨c, C, hc, hC, bound⟩ := polynomial_goal f irr deg hf
  exact ⟨c, C, hc, hC, fun k hk _ P b size valid covered =>
    (Nat.cast_le.mpr (actual_le hf P b size valid covered)).trans (bound k hk)⟩

end RootSieve
