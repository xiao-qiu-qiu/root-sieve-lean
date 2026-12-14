import NormPermutation
import NormTransport
import NormInverse
import NormDiscriminant
import Mathlib.Logic.Equiv.Fintype

namespace RootSieve
open NumberField Finset Polynomial

variable {K : Type} [Field K] [NumberField K]

private theorem local_relabel (β : 𝓞 K) {p : ℕ} (hp : p.Prime)
    (good : ¬ p ∣ generatorIndex β) (R : Finset (ZMod p))
    (bound : R.card ≤ (rootsAt (minpoly ℤ β) p).card) :
    ∃ g : ℤ[X], ∀ α : 𝓞 K, (p : 𝓞 K) ∣ α - aeval β g →
      ¬ p ∣ generatorIndex α ∧ R ⊆ rootsAt (minpoly ℤ α) p := by
  let : Fact p.Prime := ⟨hp⟩
  have nz : (p : 𝓞 K) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have : Finite (𝓞 K ⧸ Ideal.span {(p : 𝓞 K)}) :=
    Ring.HasFiniteQuotients.finiteQuotient (mt Ideal.span_singleton_eq_bot.mp nz)
  obtain ⟨T, sub, _, eq⟩ := exists_subsuperset_card_eq (subset_univ R) bound
    (card_le_card (subset_univ (rootsAt (minpoly ℤ β) p)))
  obtain ⟨σ, image⟩ := Equiv.Perm.exists_map_finset_eq _ _ eq.symm
  obtain ⟨g, h, inv, act⟩ := Residue.permute (norm_scalars K p) σ
  refine ⟨g, fun α lift => ⟨index_of_inverse hp good g h lift inv, sub.trans ?_⟩⟩
  rw [← image]
  intro r hr
  obtain ⟨a, ha, rfl⟩ := mem_map.mp hr
  rw [Equiv.coe_toEmbedding, ← act a]
  exact root_transport hp g lift ha

/-- At the selected primes one generator realizes the whole table at once.
For a partial table the generator may supply additional allowed roots. -/
theorem realize_table (β : 𝓞 K)
    (rank : (minpoly ℤ β).natDegree = Module.finrank ℚ K)
    (P : Finset ℕ) (R : (p : ℕ) → Finset (ZMod p))
    (valid : ∀ p ∈ P, p.Prime ∧ ¬ p ∣ generatorIndex β ∧
      (R p).card ≤ (rootsAt (minpoly ℤ β) p).card) :
    ∃ α : 𝓞 K, (minpoly ℤ α).natDegree = Module.finrank ℚ K ∧
      ∀ p ∈ P, ¬ p ∣ generatorIndex α ∧ R p ⊆ rootsAt (minpoly ℤ α) p := by
  classical
  rcases P.eq_empty_or_nonempty with empty | ⟨q, hq⟩
  · exact ⟨β, rank, by simp [empty]⟩
  have local_data (p : ℕ) : ∃ g : ℤ[X], p ∈ P → ∀ α : 𝓞 K,
      (p : 𝓞 K) ∣ α - aeval β g →
        ¬ p ∣ generatorIndex α ∧ R p ⊆ rootsAt (minpoly ℤ α) p := by
    by_cases hp : p ∈ P
    · obtain ⟨prime, good, bound⟩ := valid p hp
      obtain ⟨g, spec⟩ := local_relabel β prime good _ bound
      exact ⟨g, fun _ => spec⟩
    · exact ⟨0, fun mem => (hp mem).elim⟩
  choose g hg using local_data
  obtain ⟨α, lift⟩ := norm_lift β P (fun p h => (valid p h).1) g
  have all := fun p (hp : p ∈ P) => hg p hp α (lift p hp)
  exact ⟨α, generatorIndex_degree α (all q hq).1, all⟩

end RootSieve
