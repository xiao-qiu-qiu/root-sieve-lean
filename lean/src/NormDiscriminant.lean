import NormClasses
import Mathlib.RingTheory.DedekindDomain.Different
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.GroupTheory.Perm.Cycle.Type

namespace RootSieve
open Polynomial NumberField
open NumberField.RingOfIntegers (exponent)

variable {K : Type} [Field K] [NumberField K]

private theorem index_prime_dvd (β : 𝓞 K)
    (rank : (minpoly ℤ β).natDegree = Module.finrank ℚ K) {p : ℕ} (hp : p.Prime)
    (dvd : p ∣ generatorIndex β) {n : ℤ} (mem : algebraMap ℤ (𝓞 K) n ∈ conductor ℤ β) :
    (p : ℤ) ∣ n := by
  let A := Algebra.adjoin ℤ ({β} : Set (𝓞 K))
  let M := A.toSubmodule
  have same : Module.finrank ℤ M = Module.finrank ℤ (𝓞 K) := by
    change Module.finrank ℤ A = _
    rw [RingOfIntegers.rank,← rank]
    exact (Algebra.adjoin.powerBasis' β.isIntegral).finrank
  let : Finite ((𝓞 K) ⧸ M) := Submodule.finiteQuotientOfFreeOfRankEq M same
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨x,hx⟩ := exists_prime_addOrderOf_dvd_card' (G := (𝓞 K) ⧸ M) p dvd
  rw [← hx,addOrderOf_dvd_iff_zsmul_eq_zero]
  obtain ⟨y,rfl⟩ := M.mkQ_surjective x
  rw [← map_zsmul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Algebra.smul_def]
  exact mem_conductor_iff.mp mem y

private theorem resultant_in_conductor (β : 𝓞 K)
    (rank : (minpoly ℤ β).natDegree = Module.finrank ℚ K) :
    let f := minpoly ℤ β
    algebraMap ℤ (𝓞 K) (resultant f f.derivative f.natDegree (f.natDegree-1)) ∈
      conductor ℤ β := by
  intro f
  have gen : Algebra.adjoin ℚ {algebraMap (𝓞 K) K β} = ⊤ := by
    rw [← IntermediateField.adjoin_simple_eq_top_iff_of_isAlgebraic
      (Algebra.IsAlgebraic.isAlgebraic _), Field.primitive_element_iff_minpoly_natDegree_eq,
      minpoly.isIntegrallyClosed_eq_field_fractions ℚ K β.isIntegral,
      natDegree_map_eq_of_injective (IsFractionRing.injective ℤ ℚ)]
    exact rank
  have deriv : aeval β f.derivative ∈ conductor ℤ β := by
    have sub : Ideal.span {aeval β f.derivative} ≤ conductor ℤ β := by
      rw [← conductor_mul_differentIdeal ℤ ℚ K β gen]
      exact Ideal.mul_le_left
    exact (Ideal.span_singleton_le_iff_mem _).mp sub
  have pos : 0 < f.natDegree := rank.symm ▸ Module.finrank_pos
  obtain ⟨u,v,_,_,eq⟩ := exists_mul_add_mul_eq_C_resultant f f.derivative le_rfl
    (natDegree_derivative_le f) (Or.inl pos.ne')
  have atRoot := congrArg (aeval β) eq
  rw [map_add,map_mul,map_mul,aeval_C,show aeval β f = 0 from minpoly.aeval _ _,
    zero_mul,zero_add] at atRoot
  rw [← atRoot]
  exact Ideal.mul_mem_right _ _ deriv

theorem index_of_discriminant (β : 𝓞 K)
    (rank : (minpoly ℤ β).natDegree = Module.finrank ℚ K) {p : ℕ} (hp : p.Prime)
    (good : ¬ (p : ℤ) ∣ (minpoly ℤ β).discr) : ¬ p ∣ generatorIndex β := by
  intro dvd
  have pos : 0 < (minpoly ℤ β).natDegree := rank.symm ▸ Module.finrank_pos
  have bad := index_prime_dvd β rank hp dvd (resultant_in_conductor β rank)
  rw [resultant_deriv (natDegree_pos_iff_degree_pos.mp pos),
    (minpoly.monic β.isIntegral).leadingCoeff,mul_one] at bad
  have prime : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  exact (prime.dvd_or_dvd bad).elim
    (fun h => prime.not_isUnit (isUnit_of_dvd_unit (prime.dvd_of_dvd_pow h) (by simp))) good

theorem exponent_of_discriminant (β : 𝓞 K)
    (rank : (minpoly ℤ β).natDegree = Module.finrank ℚ K) {p : ℕ} (hp : p.Prime)
    (good : ¬ (p : ℤ) ∣ (minpoly ℤ β).discr) : ¬ p ∣ exponent β :=
  fun h => index_of_discriminant β rank hp good (h.trans (exponent_dvd_generatorIndex β))

end RootSieve
