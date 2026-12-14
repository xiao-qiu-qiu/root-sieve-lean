import Landau
import LandauSeries
import IdealMangoldt
import Mathlib.Algebra.BigOperators.Ring.Nat

noncomputable section
namespace RootSieve
open NumberField Finset Ideal
open scoped Classical nonZeroDivisors

variable (K : Type) [Field K] [NumberField K]

theorem ideals_one : ideals K 1 = 1 := by
  simp [ideals, Ideal.absNorm_eq_one_iff]

/-- Regroup by absolute norm, using the fibre identity from mathlib's
`NumberTheory.NumberField.DedekindZeta` (Xavier Roblot, Apache 2.0). -/
theorem ideals_partial {x : ℝ} (hx : 0 ≤ x) :
    (∑ n ∈ Icc 1 ⌊x⌋₊, (ideals K n : ℝ)) = Landau.ideals K x := by
  rw [← Nat.cast_sum, Landau.ideals]
  simp_rw [ideals, ← Nat.le_floor_iff hx]
  congr 1
  rw [← add_left_inj 1, ← card_norm_le_eq_card_norm_le_add_one,
    show Icc 1 ⌊x⌋₊ = Ioc 0 ⌊x⌋₊ from Icc_succ_left_eq_Ioc _ _,
    show 1 = Nat.card {I : Ideal (𝓞 K) // absNorm I = 0} by simp,
    sum_Ioc_add_eq_sum_Icc (Nat.zero_le _),
    ← Finset.card_preimage_eq_sum_card_image_eq
      (fun k _ => Ring.HasFiniteQuotients.finite_absNorm_eq k)]
  simp [Set.coe_eq_subtype]

theorem ideals_continuation :
    ∃ κ δ : ℝ, 0 < κ ∧ 0 < δ ∧ δ ≤ 1 ∧
      Nonempty (Landau.Continuation (fun n => (ideals K n : ℝ)) κ δ) := by
  obtain ⟨κ, δ, C, kp, dp, small, cp, bound⟩ := Landau.count K
  refine ⟨κ, δ, kp, dp, small.le, Landau.continuation (fun n => Nat.cast_nonneg _)
    kp dp small cp ?_⟩
  intro x hx
  rw [ideals_partial K (zero_le_one.trans hx)]
  exact bound x hx

end RootSieve
