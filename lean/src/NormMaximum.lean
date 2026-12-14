import NormIdentity

namespace RootSieve
open NumberField Real

variable {K : Type} [Field K] [NumberField K]

def fieldLengths (β : 𝓞 K) (k : ℕ) : Set ℕ :=
  {m | ∃ (b : ℤ) (P : Finset ℕ) (R : (p : ℕ) → Finset (ZMod p)), P.card ≤ k ∧
    (∀ p ∈ P, p.Prime ∧ Module.finrank ℚ K < p ∧ ¬ (p : ℤ) ∣ (minpoly ℤ β).discr ∧
      (R p).card ≤ (rootsAt (minpoly ℤ β) p).card) ∧
    ∀ i : ℕ, i < m → ∃ p ∈ P, ((b + (i : ℤ) : ℤ) : ZMod p) ∈ R p}

def normLengths (β : 𝓞 K) (k : ℕ) : Set ℕ :=
  {m | ∃ (b : ℤ) (N : ℕ) (α : 𝓞 K), 0 < N ∧ N.primeFactors.card ≤ k ∧
    (∀ p ∈ N.primeFactors, Module.finrank ℚ K < p ∧ ¬ (p : ℤ) ∣ (minpoly ℤ β).discr) ∧
    (minpoly ℤ α).natDegree = Module.finrank ℚ K ∧ N.Coprime (generatorIndex α) ∧
    ∀ i : ℕ, i < m →
      1 < Nat.gcd (Algebra.norm ℤ (((b + (i : ℤ) : ℤ) : 𝓞 K) - α)).natAbs N}

theorem norm_identity (β : 𝓞 K) (rank : (minpoly ℤ β).natDegree = Module.finrank ℚ K)
    (k : ℕ) :
    fieldLengths β k = normLengths β k ∧
      IsGreatest (fieldLengths β k) (sSup (normLengths β k)) ∧
      IsGreatest (normLengths β k) (sSup (fieldLengths β k)) := by
  have eq : fieldLengths β k = normLengths β k :=
    Set.ext fun m => exists_congr fun b => norm_interval_iff β rank k m b
  have ne : (fieldLengths β k).Nonempty :=
    ⟨0, 0, ∅, fun _ => ∅, by simp, by simp, by simp⟩
  obtain ⟨M, bound⟩ := finite_cover (Module.finrank ℚ K) k
  have greatest : IsGreatest (fieldLengths β k) (sSup (fieldLengths β k)) := by
    apply ne.isGreatest_csSup
    apply (Set.finite_Iic M).subset
    rintro m ⟨b, P, R, size, valid, covered⟩
    refine bound P R b m size ?_ covered
    intro p hp
    obtain ⟨prime, large, disc, cap⟩ := valid p hp
    rw [(norm_classes_eq β prime (index_of_discriminant β rank prime disc)).1] at cap
    have small := cap.trans (ideals_le_degree K prime)
    exact ⟨prime, small, small.trans_lt large⟩
  rw [← eq]
  exact ⟨rfl, greatest, greatest⟩

theorem norm_saving (K : Type) [Field K] [NumberField K]
    (degree : 2 ≤ Module.finrank ℚ K) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ β : 𝓞 K,
      (minpoly ℤ β).natDegree = Module.finrank ℚ K → ∀ k : ℕ, 3 ≤ k →
      ((sSup (fieldLengths β k) : ℕ) : ℝ) ≤ C * k ^ 2 * exp (-c * log (log k) ^ 2) := by
  obtain ⟨c, C, cp, Cp, main⟩ := norm_modulus K degree
  refine ⟨c, C, cp, Cp, ?_⟩
  intro β rank k hk
  obtain ⟨b, N, α, pos, size, good, _, cop, covered⟩ := (norm_identity β rank k).2.2.1
  exact main k hk _ N α b pos size (fun p hp => (good p hp).1) cop covered

end RootSieve
