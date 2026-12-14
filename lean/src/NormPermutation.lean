import NormRelabel

namespace RootSieve.Residue
open Polynomial Finset
noncomputable section

variable {p : ℕ} [Fact p.Prime] {N : ℕ} {A : Type*} [CommRing A]

private theorem fibres (σ : Equiv.Perm (ZMod p)) (pos : 0 < N) (j : ZMod p →+* A)
    (idem : ∀ x : A, IsIdempotentElem (x^N)) (x : A) (r : ZMod p) :
    (aeval x (relabel σ N) - j (σ r))^N = (x - j r)^N := by
  apply determined (idem _) (idem _)
  intro P hP
  let q := Ideal.Quotient.mk P
  have im (z : A ⧸ P) : IsIdempotentElem (z^N) := by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
    rw [← map_pow, IsIdempotentElem, ← map_mul, (idem a).eq]
  have h := on_domain σ pos (q.comp j) im (q x) r
  have comp : q (aeval x (relabel σ N)) = aeval (q x) (relabel σ N) :=
    (aeval_algHom_apply (Ideal.Quotient.mkₐ ℤ P) x (relabel σ N)).symm
  rw [← Ideal.Quotient.eq_zero_iff_mem, ← Ideal.Quotient.eq_zero_iff_mem,
    map_pow, map_pow, pow_eq_zero_iff pos.ne', pow_eq_zero_iff pos.ne',
    map_sub, map_sub, sub_eq_zero, sub_eq_zero, comp]
  exact h

theorem inverse (σ : Equiv.Perm (ZMod p)) (pos : 0 < N) (j : ZMod p →+* A)
    (idem : ∀ x : A, IsIdempotentElem (x^N)) (x : A) :
    aeval (aeval x (relabel σ N)) (relabel σ.symm N) = x := by
  rw [apply_relabel σ.symm N j]
  conv_lhs =>
    rhs
    rw [← Equiv.sum_comp σ]
  simp_rw [σ.symm_apply_apply, fibres σ pos j idem]
  rw [apply_relabel σ N j, add_assoc, ← sum_add_distrib, sum_eq_zero, add_zero]
  intro r _
  rw [← mul_add, sub_add_sub_cancel, sub_self, mul_zero]

theorem permute [Finite A] (j : ZMod p →+* A) (σ : Equiv.Perm (ZMod p)) :
    ∃ g h : ℤ[X], (∀ x : A, aeval (aeval x g) h = x) ∧
      ∀ r : ZMod p, aeval r g = σ r := by
  obtain ⟨N, pos, idem⟩ := uniform_power (A × ZMod p)
  have a (x : A) : IsIdempotentElem (x^N) := by
    rw [IsIdempotentElem]
    simpa using congrArg Prod.fst (idem (x, 0)).eq
  have b (r : ZMod p) : IsIdempotentElem (r^N) := by
    rw [IsIdempotentElem]
    simpa using congrArg Prod.snd (idem (0, r)).eq
  exact ⟨relabel σ N, relabel σ.symm N, inverse σ pos j a,
    on_label σ pos (RingHom.id _) b⟩

end
end RootSieve.Residue
