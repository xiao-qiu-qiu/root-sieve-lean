import Mathlib.RingTheory.Ideal.Operations
import Mathlib.Algebra.Ring.Idempotent
import Mathlib.Order.Preorder.Finite
import Mathlib.Data.Fintype.Pi

namespace RootSieve.Residue

theorem uniform_power (A : Type*) [Monoid A] [Finite A] :
    ∃ N : ℕ, 0 < N ∧ ∀ x : A, IsIdempotentElem (x^N) := by
  obtain ⟨m, n, lt, eq⟩ := Set.finite_univ.exists_lt_map_eq_of_forall_mem
    (f := fun k : ℕ => fun x : A => x^k) (fun _ => Set.mem_univ _)
  let d := n - m
  have dp : 0 < d := Nat.sub_pos_of_lt lt
  let N := d * (m+1)
  have big : m ≤ N := (Nat.le_succ m).trans (Nat.le_mul_of_pos_left _ dp)
  refine ⟨N, Nat.mul_pos dp (Nat.succ_pos _), fun x => ?_⟩
  have step (k : ℕ) (hk : m ≤ k) : x^(k+d) = x^k := by
    have h : x^n = x^m := (congrFun eq x).symm
    rw [show k+d = n + (k-m) by unfold d; omega, pow_add, h, ← pow_add, Nat.add_sub_of_le hk]
  have loop (i : ℕ) : x^(N + d*i) = x^N := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Nat.mul_succ, ← add_assoc, step _ (big.trans (Nat.le_add_right ..)), ih]
  rw [IsIdempotentElem, ← pow_add]
  exact loop (m+1)

variable {A : Type*} [CommRing A]

private theorem absorb {e f : A} (he : IsIdempotentElem e) (hf : IsIdempotentElem f)
    (test : ∀ P : Ideal A, P.IsPrime → f ∈ P → e ∈ P) : f * e = e := by
  have inc : Ideal.span {e} ≤ (Ideal.span {f}).radical := by
    rw [Ideal.radical_eq_sInf]
    apply le_sInf
    intro P hP
    exact (Ideal.span_singleton_le_iff_mem _).mpr
      (test P hP.2 ((Ideal.span_singleton_le_iff_mem _).mp hP.1))
  obtain ⟨n, mem⟩ := Ideal.mem_radical_iff.mp ((Ideal.span_singleton_le_iff_mem _).mp inc)
  have h : e ∈ Ideal.span {f} := by
    rw [← he.pow_succ_eq n, pow_succ]
    exact Ideal.mul_mem_right e _ mem
  obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton.mp h
  rw [← mul_assoc, hf.eq]

theorem determined {e f : A} (he : IsIdempotentElem e) (hf : IsIdempotentElem f)
    (test : ∀ P : Ideal A, P.IsPrime → (e ∈ P ↔ f ∈ P)) : e = f :=
  (absorb he hf (fun P hp => (test P hp).mpr)).symm.trans
    ((mul_comm f e).trans (absorb hf he (fun P hp => (test P hp).mp)))

end RootSieve.Residue
