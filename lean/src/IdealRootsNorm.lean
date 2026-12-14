import Roots
import Mathlib.NumberTheory.NumberField.Ideal.KummerDedekind
import Mathlib.Algebra.Polynomial.Degree.SmallDegree

namespace RootSieve.IdealRoots
open NumberField Polynomial Ideal
open NumberField.RingOfIntegers (monicFactorsMod mem_monicFactorsMod_iff exponent)
open NumberField.Ideal (primesOverSpanEquivMonicFactorsMod
  inertiaDeg_primesOverSpanEquivMonicFactorsMod_apply)
noncomputable section

variable {K : Type*} [Field K] {θ : 𝓞 K} {p : ℕ} [Fact p.Prime]

private def linearEquiv (θ : 𝓞 K) (p : ℕ) [Fact p.Prime] :
    ↥(rootsAt (minpoly ℤ θ) p) ≃ {Q : monicFactorsMod θ p // Q.val.natDegree = 1} := by
  have hp := Fact.out (p := p.Prime)
  have eq (Q : monicFactorsMod θ p) (hd : Q.val.natDegree = 1) :
      X - C (-Q.val.coeff 0) = Q.val := by
    rw [map_neg, sub_neg_eq_add]
    exact ((mem_monicFactorsMod_iff.mp Q.property).2.1.eq_X_add_C hd).symm
  refine {
    toFun := fun x => ⟨⟨X - C x.val, mem_monicFactorsMod_iff.mpr
      ⟨irreducible_X_sub_C _, monic_X_sub_C _, dvd_iff_isRoot.mpr
        ((mem_rootsAt _ hp _).mp x.property)⟩⟩, natDegree_X_sub_C _⟩
    invFun := fun Q => ⟨-Q.val.val.coeff 0, (mem_rootsAt _ hp _).mpr
      (dvd_iff_isRoot.mp (by rw [eq Q.val Q.property]
                             exact (mem_monicFactorsMod_iff.mp Q.val.property).2.2))⟩
    left_inv := fun x => Subtype.ext (by simp)
    right_inv := fun Q => Subtype.ext (Subtype.ext (eq Q.val Q.property)) }

variable [NumberField K]

private theorem over_of_norm {I : Ideal (𝓞 K)} (h : absNorm I = p) :
    I ∈ (span {(p : ℤ)}).primesOver (𝓞 K) := by
  have hp : (absNorm I).Prime := h.symm ▸ Fact.out (p := p.Prime)
  refine ⟨isPrime_of_irreducible_absNorm ((Nat.irreducible_iff_nat_prime _).mpr hp), ⟨?_⟩⟩
  rw [← h]
  exact span_singleton_absNorm hp

private def normEquiv (hp : ¬p ∣ exponent θ) :
    {I : Ideal (𝓞 K) // absNorm I = p} ≃
      {Q : monicFactorsMod θ p // Q.val.natDegree = 1} := by
  let P := span {(p : ℤ)}
  let e : {I : P.primesOver (𝓞 K) // absNorm I.val = p} ≃
      {I : Ideal (𝓞 K) // absNorm I = p} :=
    Equiv.subtypeSubtypeEquivSubtype (fun {_} h => over_of_norm h)
  refine e.symm.trans ((primesOverSpanEquivMonicFactorsMod hp).subtypeEquiv ?_)
  intro I
  have prime := Fact.out (p := p.Prime)
  have : Infinite (𝓞 K) := Infinite.of_injective _ (Nat.cast_injective (R := 𝓞 K))
  have hP : P.absNorm = p := by simp [P]
  have h := Ideal.absNorm_pow_inertiaDeg (p := P) (q := I.val)
  rw [hP] at h
  rw [← h, ← inertiaDeg_primesOverSpanEquivMonicFactorsMod_apply hp I]
  simpa only [pow_one] using (pow_right_strictMono₀ prime.one_lt).injective.eq_iff
    (a := I.val.inertiaDeg ℤ) (b := 1)

theorem norm_count (hp : ¬p ∣ exponent θ) :
    (rootsAt (minpoly ℤ θ) p).card = Nat.card {I : Ideal (𝓞 K) // absNorm I = p} := by
  simpa only [Nat.card_coe_set_eq, Nat.card_eq_fintype_card, Fintype.card_coe] using
    Nat.card_congr ((linearEquiv θ p).trans (normEquiv hp).symm)

end
end RootSieve.IdealRoots
