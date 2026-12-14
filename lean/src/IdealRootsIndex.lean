import IdealRootsNorm
import Mathlib.RingTheory.IsAdjoinRoot

namespace RootSieve.IdealRoots
open NumberField Polynomial
open NumberField.RingOfIntegers (exponent exponent_eq_sInf)
open scoped QuotientGroup

theorem exponent_pos {K : Type*} [Field K] [NumberField K] {θ : 𝓞 K}
    (h : (minpoly ℤ θ).natDegree = Module.finrank ℚ K) : 0 < exponent θ := by
  let A := Algebra.adjoin ℤ ({θ} : Set (𝓞 K))
  let M := A.toSubmodule
  have rank : Module.finrank ℤ M = Module.finrank ℤ (𝓞 K) := by
    change Module.finrank ℤ A = _
    rw [NumberField.RingOfIntegers.rank, ← h]
    exact (Algebra.adjoin.powerBasis' θ.isIntegral).finrank
  have : Finite ((𝓞 K) ⧸ M) := Submodule.finiteQuotientOfFreeOfRankEq M rank
  let d := Nat.card ((𝓞 K) ⧸ M)
  have hd : 0 < d := Nat.card_pos
  have mem : (d : 𝓞 K) ∈ conductor ℤ θ := by
    rw [mem_conductor_iff]
    intro b
    change (d : 𝓞 K) * b ∈ M
    rw [← nsmul_eq_mul, ← Submodule.Quotient.mk_eq_zero]
    change M.mkQ (d • b) = 0
    rw [map_nsmul]
    exact card_nsmul_eq_zero'
  rw [exponent_eq_sInf]
  exact (Nat.sInf_mem (show {n : ℕ | 0 < n ∧ (n : 𝓞 K) ∈ conductor ℤ θ}.Nonempty from
    ⟨d, hd, mem⟩)).1

end RootSieve.IdealRoots
