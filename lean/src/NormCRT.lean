import NormClasses
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed

namespace RootSieve
open NumberField Polynomial

variable {K : Type} [Field K] [NumberField K]

omit [NumberField K] in
theorem norm_lift (β : 𝓞 K) (P : Finset ℕ) (prime : ∀ p ∈ P, p.Prime)
    (g : ℕ → ℤ[X]) :
    ∃ α : 𝓞 K, ∀ p ∈ P, (p : 𝓞 K) ∣ α - aeval β (g p) := by
  let I (p : P) := Ideal.span {(p.val : 𝓞 K)}
  have cop : Pairwise (Function.onFun IsCoprime I) := by
    intro p q ne
    have h := (Nat.coprime_primes (prime p.val p.property) (prime q.val q.property)).mpr
      (fun eq => ne (Subtype.ext eq))
    exact (Ideal.isCoprime_span_singleton_iff _ _).mpr (h.cast (R := 𝓞 K))
  obtain ⟨α, hα⟩ := Ideal.pi_quotient_surjective cop
    (fun p => Ideal.Quotient.mk (I p) (aeval β (g p.val)))
  refine ⟨α, fun p hp => ?_⟩
  exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp (hα ⟨p, hp⟩))

theorem norm_value_iff (α : 𝓞 K) {p : ℕ} (hp : p.Prime) (n : ℤ) :
    (p : ℤ) ∣ Algebra.norm ℤ ((n : 𝓞 K) - α) ↔
      (n : ZMod p) ∈ rootsAt (minpoly ℤ α) p := by
  classical
  refine ⟨norm_mem_roots α hp n, fun h => ?_⟩
  have root := (cast_mem_rootsAt _ hp n).mp h
  let b := Module.Free.chooseBasis ℤ (𝓞 K)
  have div : minpoly ℤ α ∣ (Algebra.leftMulMatrix b α).charpoly :=
    minpoly.isIntegrallyClosed_dvd (Algebra.IsIntegral.isIntegral α)
      (Algebra.aeval_charpoly_leftMulMatrix b α)
  have hit := root.trans (map_dvd (evalRingHom n) div)
  rw [coe_evalRingHom, Matrix.eval_charpoly] at hit
  have scalar : Matrix.scalar (Module.Free.ChooseBasisIndex ℤ (𝓞 K)) n = (n : Matrix _ _ ℤ) := by
    simpa only [Int.cast_id] using map_intCast
      (Matrix.scalar (Module.Free.ChooseBasisIndex ℤ (𝓞 K)) : ℤ →+* _) n
  rw [scalar] at hit
  rw [Algebra.norm_eq_matrix_det b, map_sub, map_intCast]
  exact hit

end RootSieve
