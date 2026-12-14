import IdealRootsNorm
import IdealMangoldtBasic

namespace RootSieve
open NumberField Polynomial
open NumberField.RingOfIntegers (exponent)

variable {K : Type} [Field K] [NumberField K]

noncomputable def generatorIndex (α : 𝓞 K) :=
  (Algebra.adjoin ℤ ({α} : Set (𝓞 K))).toSubmodule.toAddSubgroup.index

omit [NumberField K] in
theorem exponent_dvd_generatorIndex (α : 𝓞 K) : exponent α ∣ generatorIndex α := by
  let A := (Algebra.adjoin ℤ ({α} : Set (𝓞 K))).toSubmodule.toAddSubgroup
  have mem : (generatorIndex α : ℤ) ∈ (conductor ℤ α).under ℤ := by
    rw [Ideal.under_def, Ideal.mem_comap, map_natCast, mem_conductor_iff]
    intro b
    rw [← nsmul_eq_mul]
    exact A.nsmul_index_mem b
  rw [← Int.ideal_span_absNorm_eq_self ((conductor ℤ α).under ℤ),
    Ideal.mem_span_singleton, Int.natCast_dvd_natCast] at mem
  exact mem

theorem norm_mem_roots (α : 𝓞 K) {p : ℕ} (hp : p.Prime) (n : ℤ)
    (divides : (p : ℤ) ∣ Algebra.norm ℤ ((n : 𝓞 K) - α)) :
    (n : ZMod p) ∈ rootsAt (minpoly ℤ α) p := by
  have hd : p ∣ Ideal.absNorm (Ideal.span {((n : 𝓞 K) - α)}) := by
    rw [Ideal.absNorm_span_singleton]
    simpa using Int.natAbs_dvd_natAbs.mpr divides
  obtain ⟨P, _, under, dvd⟩ := Ideal.exists_isMaximal_dvd_of_dvd_absNorm' hp _ hd
  have mem := (Ideal.span_singleton_le_iff_mem _).mp (Ideal.dvd_iff_le.mp dvd)
  let i := algebraMap ℤ (𝓞 K)
  have diff := sub_dvd_eval_sub (i n) α ((minpoly ℤ α).map i)
  rw [eval_map_apply, eval_map, ← aeval_def, minpoly.aeval, sub_zero] at diff
  have lift : (minpoly ℤ α).eval n ∈ P.under ℤ := by
    change i ((minpoly ℤ α).eval n) ∈ P
    have cast : i n = (n : 𝓞 K) := by simp [i, algebraMap_int_eq]
    exact Ideal.mem_of_dvd P diff (by rw [cast]; exact mem)
  rw [under, Ideal.mem_span_singleton] at lift
  exact (cast_mem_rootsAt _ hp n).mpr lift

theorem norm_classes_eq (α : 𝓞 K) {p : ℕ} (hp : p.Prime) (good : ¬p ∣ generatorIndex α) :
    (rootsAt (minpoly ℤ α) p).card = ideals K p ∧
      ∀ n : ℤ, (p : ℤ) ∣ Algebra.norm ℤ ((n : 𝓞 K) - α) →
        (n : ZMod p) ∈ rootsAt (minpoly ℤ α) p := by
  have : Fact p.Prime := ⟨hp⟩
  have he : ¬p ∣ exponent α := fun h => good (h.trans (exponent_dvd_generatorIndex α))
  exact ⟨IdealRoots.norm_count he, norm_mem_roots α hp⟩

theorem norm_classes (α : 𝓞 K) {p : ℕ} (hp : p.Prime) (good : ¬p ∣ generatorIndex α) :
    ∃ R : Finset (ZMod p), R.card ≤ ideals K p ∧
      ∀ n : ℤ, (p : ℤ) ∣ Algebra.norm ℤ ((n : 𝓞 K) - α) → (n : ZMod p) ∈ R := by
  obtain ⟨card, mem⟩ := norm_classes_eq α hp good
  exact ⟨rootsAt (minpoly ℤ α) p, card.le, mem⟩

end RootSieve
