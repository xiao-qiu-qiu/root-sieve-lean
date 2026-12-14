import NormClasses
import Mathlib.GroupTheory.IndexNSmul
import Mathlib.RingTheory.Nakayama
import Mathlib.RingTheory.IsAdjoinRoot

namespace RootSieve
open NumberField Polynomial
open scoped Pointwise

variable {K : Type} [Field K] [NumberField K]

private theorem index_dvd_of_smul (M : Submodule ℤ (𝓞 K)) {r : ℤ}
    (hr : r • (⊤ : Submodule ℤ (𝓞 K)) ≤ M) :
    M.toAddSubgroup.index ∣ r.natAbs ^ Module.finrank ℤ (𝓞 K) := by
  rw [← AddSubgroup.index_range_nsmul]
  apply AddSubgroup.index_dvd_of_le
  rintro _ ⟨x, rfl⟩
  change r.natAbs • x ∈ M
  have mem := hr (Submodule.smul_mem_pointwise_smul x r ⊤ (Submodule.mem_top))
  rw [← Nat.cast_smul_eq_nsmul ℤ, Int.natCast_natAbs]
  rcases le_total 0 r with pos | neg
  · rwa [abs_of_nonneg pos]
  · rw [abs_of_nonpos neg, neg_smul]
    exact M.neg_mem mem

private theorem index_of_generated (α : 𝓞 K) {p : ℕ} (hp : p.Prime)
    (gen : ∀ x : 𝓞 K, ∃ g : ℤ[X], (p : 𝓞 K) ∣ x - aeval α g) :
    ¬ p ∣ generatorIndex α := by
  let M := (Algebra.adjoin ℤ ({α} : Set (𝓞 K))).toSubmodule
  let I := Ideal.span {(p : ℤ)}
  have cover : (⊤ : Submodule ℤ (𝓞 K)) ≤ M ⊔ I • (⊤ : Submodule ℤ (𝓞 K)) := by
    intro x _
    obtain ⟨g, y, eq⟩ := gen x
    have mem : aeval α g ∈ M := by
      change aeval α g ∈ Algebra.adjoin ℤ ({α} : Set (𝓞 K))
      rw [Algebra.adjoin_singleton_eq_range_aeval]
      exact ⟨g, rfl⟩
    refine Submodule.mem_sup.mpr ⟨aeval α g, mem, x - aeval α g, ?_, by abel⟩
    rw [eq, ← Int.cast_natCast, ← zsmul_eq_mul]
    exact Submodule.smul_mem_smul (Ideal.subset_span (Set.mem_singleton _)) Submodule.mem_top
  obtain ⟨r, modp, hr⟩ := Submodule.exists_sub_one_mem_and_smul_le_of_fg_of_le_sup
    (Module.Finite.fg_top (R := ℤ) (M := 𝓞 K)) le_rfl cover
  intro dvd
  have rdvd := hp.dvd_of_dvd_pow (dvd.trans (index_dvd_of_smul M hr))
  have div : (p : ℤ) ∣ r := Int.natAbs_dvd_natAbs.mp (by simpa using rdvd)
  have one : (p : ℤ) ∣ 1 := by
    have := dvd_sub div (Ideal.mem_span_singleton.mp modp)
    simpa only [sub_sub_cancel] using this
  exact (Nat.prime_iff_prime_int.mp hp).not_isUnit (isUnit_of_dvd_one one)

theorem generatorIndex_iff (α : 𝓞 K) {p : ℕ} (hp : p.Prime) :
    ¬ p ∣ generatorIndex α ↔
      ∀ x : 𝓞 K, ∃ g : ℤ[X], (p : 𝓞 K) ∣ x - aeval α g := by
  refine ⟨?_, index_of_generated α hp⟩
  intro good x
  let M := (Algebra.adjoin ℤ ({α} : Set (𝓞 K))).toSubmodule
  have cop : IsCoprime (p : ℤ) (generatorIndex α : ℤ) :=
    Int.isCoprime_iff_nat_coprime.mpr (by simpa using hp.coprime_iff_not_dvd.mpr good)
  obtain ⟨u, v, bez⟩ := cop
  have mem : v • (generatorIndex α • x) ∈ M := M.smul_mem v (M.toAddSubgroup.nsmul_index_mem x)
  change v • (generatorIndex α • x) ∈ Algebra.adjoin ℤ ({α} : Set (𝓞 K)) at mem
  rw [Algebra.adjoin_singleton_eq_range_aeval] at mem
  obtain ⟨g, hg⟩ := mem
  refine ⟨g, u • x, ?_⟩
  have eq := congrArg (fun z : ℤ => z • x) bez
  simp only [add_smul, mul_smul, one_smul, Nat.cast_smul_eq_nsmul] at eq
  change aeval α g = v • (generatorIndex α • x) at hg
  rw [hg, ← nsmul_eq_mul, ← smul_comm u p x]
  exact sub_eq_of_eq_add eq.symm

theorem generatorIndex_degree (α : 𝓞 K) {p : ℕ} (good : ¬ p ∣ generatorIndex α) :
    (minpoly ℤ α).natDegree = Module.finrank ℚ K := by
  let M := (Algebra.adjoin ℤ ({α} : Set (𝓞 K))).toSubmodule
  have nz : generatorIndex α ≠ 0 := fun h => good (h.symm ▸ dvd_zero p)
  have finite : Finite ((𝓞 K) ⧸ M) := (Nat.card_ne_zero.mp nz).2
  have rank := (Submodule.finiteQuotient_iff M).mp finite
  rw [← NumberField.RingOfIntegers.rank, ← rank]
  exact (Algebra.adjoin.powerBasis' α.isIntegral).finrank.symm

end RootSieve
