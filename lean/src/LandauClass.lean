import LandauLattice

/-!
The class representative equivalence and the finite class sum below are adapted
from `Mathlib.NumberTheory.NumberField.Ideal.Asymptotics` (Xavier Roblot, Apache 2.0).
-/

noncomputable section
namespace RootSieve.Landau
open Ideal NumberField NumberField.mixedEmbedding fundamentalCone NumberField.Units
  Filter Submodule
open scoped Classical nonZeroDivisors

variable (K : Type*) [Field K] [NumberField K]

def inClass (c : ClassGroup (𝓞 K)) (x : ℝ) : ℝ :=
  Nat.card {I : (Ideal (𝓞 K))⁰ // absNorm (I : Ideal (𝓞 K)) ≤ x ∧ ClassGroup.mk0 I = c}

private theorem reduce_class (c : ClassGroup (𝓞 K)) (J : (Ideal (𝓞 K))⁰)
    (hJ : ClassGroup.mk0 J = c⁻¹) (s : ℝ) :
    Nat.card {I : (Ideal (𝓞 K))⁰ // absNorm (I : Ideal (𝓞 K)) ≤ s ∧ ClassGroup.mk0 I = c}
      = Nat.card {I : (Ideal (𝓞 K))⁰ // (J : Ideal (𝓞 K)) ∣ I ∧ IsPrincipal (I : Ideal (𝓞 K)) ∧
        absNorm (I : Ideal (𝓞 K)) ≤ s * absNorm (J : Ideal (𝓞 K))} := by
  simp_rw [← nonZeroDivisors_dvd_iff_dvd_coe]
  refine Nat.card_congr ?_
  refine ((Equiv.dvd J).subtypeEquiv fun I => ?_).trans
    (Equiv.subtypeSubtypeEquivSubtypeInter (fun I : (Ideal (𝓞 K))⁰ => J ∣ I) _)
  rw [← ClassGroup.mk0_eq_one_iff (SetLike.coe_mem _)]
  simp_rw [Equiv.dvd_apply, Submonoid.coe_mul, ← Submonoid.mul_def, _root_.map_mul, hJ,
    inv_mul_eq_one, Nat.cast_mul, mul_comm s, eq_comm, and_comm, and_congr_left_iff]
  exact fun _ =>
    (mul_le_mul_iff_of_pos_left (Nat.cast_pos.mpr (absNorm_pos_of_nonZeroDivisors J))).symm

theorem region_count (c : ClassGroup (𝓞 K)) (J : (Ideal (𝓞 K))⁰)
    (hJ : ClassGroup.mk0 J = c⁻¹) (x : ℝ) :
    (Nat.card ↥(region K (x * absNorm J.1) ∩
      (idealLattice K (FractionalIdeal.mk0 K J) : Set (mixedSpace K))) : ℝ) =
      inClass K c x * torsionOrder K := by
  rw [inClass, reduce_class K c J hJ, ← Nat.cast_mul, card_isPrincipal_dvd_norm_le]
  congr 1
  refine Nat.card_congr ((Equiv.subtypeEquivProp ?_).trans
    (Equiv.subtypeSubtypeEquivSubtypeInter (fun a => a ∈ idealSet K J)
      (mixedEmbedding.norm · ≤ x * absNorm J.1)).symm)
  ext z
  simp only [region, idealSet, Set.mem_inter_iff, Set.mem_ofPred_eq]
  tauto

private theorem rescale {n t x a k C p : ℝ} (xp : 0 < x) (ap : 0 < a) (tp : 0 < t)
    (h : |n * t - k * (x*a)| ≤ C * (x*a)^p) :
    |n - k * a / t * x| ≤ C * a ^ p / t * x^p := by
  rw [Real.mul_rpow xp.le ap.le] at h
  rw [show n - k * a / t * x = (n * t - k * (x * a)) / t by field_simp,
    abs_div, abs_of_pos tp]
  exact (div_le_div_of_nonneg_right h tp.le).trans_eq (by ring)

theorem class_bound (c : ClassGroup (𝓞 K)) :
    ∃ k C : ℝ, 0 < k ∧ 0 < C ∧ ∀ᶠ x : ℝ in atTop,
      |inClass K c x - k*x| ≤ C*x^(1-delta K) := by
  obtain ⟨J, hJ⟩ := ClassGroup.mk0_surjective c⁻¹
  obtain ⟨k, C, kp, cp, estimate⟩ := lattice K (idealLattice K (FractionalIdeal.mk0 K J))
  let a : ℝ := absNorm J.1
  let t : ℝ := torsionOrder K
  have ap : 0 < a := Nat.cast_pos.mpr (absNorm_pos_of_nonZeroDivisors J)
  have tp : 0 < t := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (torsionOrder_ne_zero K))
  refine ⟨k * a / t, C * a ^ (1-delta K) / t, by positivity, by positivity, ?_⟩
  have grow : Tendsto (fun x : ℝ => x * a) atTop atTop := tendsto_id.atTop_mul_const' ap
  filter_upwards [grow.eventually estimate, eventually_gt_atTop (0 : ℝ)] with x h xp
  rw [region_count K c J hJ] at h
  exact rescale xp ap tp h

theorem sum_classes {x : ℝ} (hx : 0 ≤ x) :
    (Nat.card {I : (Ideal (𝓞 K))⁰ // absNorm (I : Ideal (𝓞 K)) ≤ x} : ℝ) =
      ∑ c : ClassGroup (𝓞 K), inClass K c x := by
  have : Fintype {I : (Ideal (𝓞 K))⁰ // absNorm (I : Ideal (𝓞 K)) ≤ x} := by
    simp_rw [← Nat.le_floor_iff hx]
    exact @Fintype.ofFinite _ (Ring.HasFiniteQuotients.finite_absNorm_le₀ ⌊x⌋₊)
  let e := fun c : ClassGroup (𝓞 K) => Equiv.subtypeSubtypeEquivSubtypeInter
    (fun I : (Ideal (𝓞 K))⁰ => absNorm I.1 ≤ x) (fun I => ClassGroup.mk0 I = c)
  simp_rw [inClass, ← Nat.card_congr (e _), Nat.card_eq_fintype_card, Fintype.subtype_card]
  rw [Fintype.card, Finset.card_eq_sum_card_fiberwise (f := fun I => ClassGroup.mk0 I.1)
    (t := Finset.univ) (fun _ _ => Finset.mem_univ _), Nat.cast_sum]

end RootSieve.Landau
