import NormIdempotent
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.RingTheory.Ideal.Quotient.Operations

namespace RootSieve.Residue
open Polynomial Finset
noncomputable section

variable {p : ℕ} [Fact p.Prime] {N : ℕ}

def relabel (σ : Equiv.Perm (ZMod p)) (N : ℕ) : ℤ[X] :=
  X + ∑ a : ZMod p, (1 - (X - C (a.val : ℤ))^N) *
    (C ((σ a).val : ℤ) - C (a.val : ℤ))

variable {A B : Type*} [CommRing A] [CommRing B]

theorem apply_relabel (σ : Equiv.Perm (ZMod p)) (N : ℕ) (j : ZMod p →+* A) (x : A) :
    aeval x (relabel σ N) =
      x + ∑ a : ZMod p, (1 - (x - j a)^N) * (j (σ a) - j a) := by
  have val (a : ZMod p) : (a.val : A) = j a := by
    rw [← map_natCast j, ZMod.natCast_zmod_val]
  simp only [relabel, map_add, aeval_X, map_sum, map_sub, map_mul, map_one,
    map_pow, map_natCast, val]

variable [IsDomain B]

private theorem power_one {z : B} (idem : IsIdempotentElem (z^N)) (nz : z ≠ 0) :
    z^N = 1 := by
  exact mul_left_cancel₀ (pow_ne_zero N nz) (idem.eq.trans (mul_one _).symm)

theorem on_label (σ : Equiv.Perm (ZMod p)) (pos : 0 < N) (j : ZMod p →+* B)
    (idem : ∀ x : B, IsIdempotentElem (x^N)) (r : ZMod p) :
    aeval (j r) (relabel σ N) = j (σ r) := by
  rw [apply_relabel σ N j, sum_eq_single_of_mem r (mem_univ _)]
  · simp [zero_pow pos.ne']
  intro a _ ne
  have nz := sub_ne_zero.mpr (j.injective.ne ne.symm)
  rw [power_one (idem _) nz, sub_self, zero_mul]

theorem off_labels (σ : Equiv.Perm (ZMod p)) (j : ZMod p →+* B)
    (idem : ∀ x : B, IsIdempotentElem (x^N)) {x : B} (miss : ∀ r, x ≠ j r) :
    aeval x (relabel σ N) = x := by
  rw [apply_relabel σ N j, sum_eq_zero, add_zero]
  intro a _
  rw [power_one (idem _) (sub_ne_zero.mpr (miss a)), sub_self, zero_mul]

theorem on_domain (σ : Equiv.Perm (ZMod p)) (pos : 0 < N) (j : ZMod p →+* B)
    (idem : ∀ x : B, IsIdempotentElem (x^N)) (x : B) (r : ZMod p) :
    aeval x (relabel σ N) = j (σ r) ↔ x = j r := by
  by_cases h : ∃ a, x = j a
  · obtain ⟨a, rfl⟩ := h
    rw [on_label σ pos j idem, j.injective.eq_iff, σ.injective.eq_iff, j.injective.eq_iff]
  push Not at h
  rw [off_labels σ j idem h]
  exact iff_of_false (h _) (h _)

end
end RootSieve.Residue
