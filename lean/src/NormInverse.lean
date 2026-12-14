import NormGeneration

namespace RootSieve
open NumberField Polynomial

noncomputable def norm_scalars (K : Type) [Field K] [NumberField K] (p : ℕ) [Fact p.Prime] :
    ZMod p →+* 𝓞 K ⧸ Ideal.span {(p : 𝓞 K)} := by
  let I := Ideal.span {(p : 𝓞 K)}
  let f := (Ideal.Quotient.mk I).comp (Int.castRingHom (𝓞 K))
  have zero : ∀ z ∈ Ideal.span {(p : ℤ)}, f z = 0 := by
    intro z hz
    obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton.mp hz
    have hp : f p = 0 := by
      rw [RingHom.comp_apply, map_natCast, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.subset_span (Set.mem_singleton _)
    rw [map_mul, hp, zero_mul]
  exact (Ideal.Quotient.lift _ f zero).comp (Int.quotientSpanNatEquivZMod p).symm.toRingHom

theorem index_of_inverse {K : Type} [Field K] [NumberField K] {α β : 𝓞 K} {p : ℕ}
    (hp : p.Prime) (good : ¬ p ∣ generatorIndex β) (g h : ℤ[X])
    (lift : (p : 𝓞 K) ∣ α - aeval β g)
    (inv : ∀ x : 𝓞 K ⧸ Ideal.span {(p : 𝓞 K)}, aeval (aeval x g) h = x) :
    ¬ p ∣ generatorIndex α := by
  let I := Ideal.span {(p : 𝓞 K)}
  let π := Ideal.Quotient.mkₐ ℤ I
  have modp (x y : 𝓞 K) : π x = π y ↔ (p : 𝓞 K) ∣ x - y :=
    Ideal.Quotient.eq.trans Ideal.mem_span_singleton
  have same : π α = aeval (π β) g :=
    ((modp _ _).mpr lift).trans (aeval_algHom_apply π β g).symm
  apply (generatorIndex_iff α hp).mpr
  intro x
  obtain ⟨q, hq⟩ := (generatorIndex_iff β hp).mp good x
  refine ⟨q.comp h, (modp _ _).mp ?_⟩
  rw [← aeval_algHom_apply, aeval_comp, same, inv, aeval_algHom_apply]
  exact (modp _ _).mpr hq

end RootSieve
