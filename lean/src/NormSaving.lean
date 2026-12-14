import PolynomialSaving
import IdealProxy
import ProfileTransfer
import NormClasses

open Real NumberField Filter
namespace RootSieve

variable (K : Type) [Field K] [NumberField K]

/-- One arbitrary class per ideal of norm p. The profile at small primes is
discarded to ensure a missing class even in a completely split fibre. -/
theorem degree_one_cover (degree : 2 ≤ Module.finrank ℚ K) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ k : ℕ, 3 ≤ k → ∀ m : ℕ, ∀ P : Finset ℕ,
      ∀ R : (p : ℕ) → Finset (ZMod p), ∀ b : ℤ, P.card ≤ k →
      (∀ p ∈ P, p.Prime ∧ Module.finrank ℚ K < p ∧
        (R p).card ≤ Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = p}) →
      (∀ i : ℕ, i < m → ∃ p ∈ P, ((b + (i : ℤ) : ℤ) : ZMod p) ∈ R p) →
      (m : ℝ) ≤ C * k ^ 2 * exp (-c * log (log k) ^ 2) := by
  obtain ⟨f, irr, deg, hf, same⟩ := ideal_proxy K degree
  let ν := fun p => if Module.finrank ℚ K < p then ideals K p else 0
  have small : ∀ p : ℕ, p.Prime → ν p < p := by
    intro p hp
    unfold ν
    split
    · next h => exact (ideals_le_degree K hp).trans_lt h
    · exact hp.pos
  have bound : ∀ᶠ p : ℕ in atTop, p.Prime → ν p ≤ (rootsAt f p).card := by
    filter_upwards [same, eventually_gt_atTop (Module.finrank ℚ K)] with p h large prime
    rw [h prime, show ν p = ideals K p from ite_eq_left large]
  obtain ⟨c, C, hc, hC, main⟩ := eventual_cover hf (polynomial_goal f irr deg hf) ν small bound
  refine ⟨c, C, hc, hC, ?_⟩
  intro k hk m P R b size valid covered
  refine main k hk m P R b size ?_ covered
  intro p hp
  obtain ⟨prime, large, cap⟩ := valid p hp
  exact ⟨prime, by rw [show ν p = ideals K p from ite_eq_left large]; exact cap⟩

/-- Uniform in the integral element. The index condition is imposed at selected
primes only, with no restriction on the field discriminant. -/
theorem norm_values (degree : 2 ≤ Module.finrank ℚ K) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ k : ℕ, 3 ≤ k → ∀ m : ℕ, ∀ P : Finset ℕ,
      ∀ α : 𝓞 K, ∀ b : ℤ, P.card ≤ k →
      (∀ p ∈ P, p.Prime ∧ Module.finrank ℚ K < p ∧
        ¬ p ∣ (Algebra.adjoin ℤ ({α} : Set (𝓞 K))).toSubmodule.toAddSubgroup.index) →
      (∀ i : ℕ, i < m → ∃ p ∈ P, (p : ℤ) ∣ Algebra.norm ℤ (((b + (i : ℤ) : ℤ) : 𝓞 K) - α)) →
      (m : ℝ) ≤ C * k ^ 2 * exp (-c * log (log k) ^ 2) := by
  obtain ⟨c, C, hc, hC, main⟩ := degree_one_cover K degree
  refine ⟨c, C, hc, hC, ?_⟩
  intro k hk m P α b size valid covered
  refine main k hk m P (rootsAt (minpoly ℤ α)) b size ?_ ?_
  · intro p hp
    obtain ⟨prime, large, good⟩ := valid p hp
    exact ⟨prime, large, (norm_classes_eq α prime good).1.le⟩
  · intro i hi
    obtain ⟨p, hp, dvd⟩ := covered i hi
    exact ⟨p, hp, norm_mem_roots α (valid p hp).1 _ dvd⟩

end RootSieve
