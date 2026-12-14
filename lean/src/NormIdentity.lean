import Modulus
import NormRealization
import NormSaving

namespace RootSieve
open NumberField Finset Real

variable {K : Type} [Field K] [NumberField K]

/-- N2 for each interval separately, with the same integer starting point.
The degree condition on the minimal polynomial says that the element generates K. -/
theorem norm_interval_iff (β : 𝓞 K)
    (rank : (minpoly ℤ β).natDegree = Module.finrank ℚ K)
    (k m : ℕ) (b : ℤ) :
    (∃ (P : Finset ℕ) (R : (p : ℕ) → Finset (ZMod p)), P.card ≤ k ∧
      (∀ p ∈ P, p.Prime ∧ Module.finrank ℚ K < p ∧
        ¬ (p : ℤ) ∣ (minpoly ℤ β).discr ∧
        (R p).card ≤ (rootsAt (minpoly ℤ β) p).card) ∧
      ∀ i : ℕ, i < m → ∃ p ∈ P, ((b + (i : ℤ) : ℤ) : ZMod p) ∈ R p) ↔
    (∃ (N : ℕ) (α : 𝓞 K), 0 < N ∧ N.primeFactors.card ≤ k ∧
      (∀ p ∈ N.primeFactors, Module.finrank ℚ K < p ∧ ¬ (p : ℤ) ∣ (minpoly ℤ β).discr) ∧
      (minpoly ℤ α).natDegree = Module.finrank ℚ K ∧ N.Coprime (generatorIndex α) ∧
      ∀ i : ℕ, i < m →
        1 < Nat.gcd (Algebra.norm ℤ (((b + (i : ℤ) : ℤ) : 𝓞 K) - α)).natAbs N) := by
  constructor
  · rintro ⟨P, R, size, valid, cover⟩
    obtain ⟨α, full, inc⟩ := realize_table β rank P R (by
      intro p hp
      obtain ⟨prime, _, disc, bound⟩ := valid p hp
      exact ⟨prime, index_of_discriminant β rank prime disc, bound⟩)
    let N := ∏ p ∈ P, p
    have pos : 0 < N := prod_pos fun p hp => (valid p hp).1.pos
    have factors : N.primeFactors = P := Nat.primeFactors_prod fun p hp => (valid p hp).1
    refine ⟨N, α, pos, ?_, ?_, full, ?_, ?_⟩
    · rwa [factors]
    · rw [factors]
      exact fun p hp => ⟨(valid p hp).2.1, (valid p hp).2.2.1⟩
    · rw [coprime_factors pos, factors]
      exact fun p hp => (inc p hp).1
    · intro i hi
      obtain ⟨p, hp, r⟩ := cover i hi
      rw [gcd_hit pos, factors]
      exact ⟨p, hp, (norm_value_iff α (valid p hp).1 _).mpr ((inc p hp).2 r)⟩
  · rintro ⟨N, α, pos, size, good, _, cop, cover⟩
    refine ⟨N.primeFactors, rootsAt (minpoly ℤ α), size, ?_, ?_⟩
    · intro p hp
      have prime := Nat.prime_of_mem_primeFactors hp
      obtain ⟨large, disc⟩ := good p hp
      have hα := (coprime_factors pos _).mp cop p hp
      have hβ := index_of_discriminant β rank prime disc
      exact ⟨prime, large, disc, ((norm_classes_eq α prime hα).1.trans
        (norm_classes_eq β prime hβ).1.symm).le⟩
    · intro i hi
      obtain ⟨p, hp, dvd⟩ := (gcd_hit pos _).mp (cover i hi)
      exact ⟨p, hp, norm_mem_roots α (Nat.prime_of_mem_primeFactors hp) _ dvd⟩

/-- A single constant pair works for all admissible moduli and integral generators. -/
theorem norm_modulus (K : Type) [Field K] [NumberField K]
    (degree : 2 ≤ Module.finrank ℚ K) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ k : ℕ, 3 ≤ k → ∀ m N : ℕ, ∀ α : 𝓞 K, ∀ b : ℤ,
      0 < N → N.primeFactors.card ≤ k → (∀ p ∈ N.primeFactors, Module.finrank ℚ K < p) →
      N.Coprime (Algebra.adjoin ℤ ({α} : Set (𝓞 K))).toSubmodule.toAddSubgroup.index →
      (∀ i : ℕ, i < m →
        1 < Nat.gcd (Algebra.norm ℤ (((b + (i : ℤ) : ℤ) : 𝓞 K) - α)).natAbs N) →
      (m : ℝ) ≤ C * k ^ 2 * exp (-c * log (log k) ^ 2) := by
  obtain ⟨c, C, cp, Cp, main⟩ := norm_values K degree
  refine ⟨c, C, cp, Cp, ?_⟩
  intro k hk m N α b pos size large cop covered
  refine main k hk m N.primeFactors α b size ?_ ?_
  · exact fun p hp => ⟨Nat.prime_of_mem_primeFactors hp, large p hp,
      (coprime_factors pos _).mp cop p hp⟩
  exact fun i hi => (gcd_hit pos _).mp (covered i hi)

end RootSieve
