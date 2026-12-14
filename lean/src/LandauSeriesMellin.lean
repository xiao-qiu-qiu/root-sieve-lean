import LandauSeriesModel
import Mathlib.Analysis.Complex.CauchyIntegral

namespace RootSieve.Landau
open Filter Finset Asymptotics MeasureTheory
open scoped Topology
noncomputable section

def ErrorBound (w : ℕ → ℝ) (κ δ C : ℝ) : Prop :=
  ∀ x : ℝ, 1 ≤ x → |(∑ n ∈ Icc 1 ⌊x⌋₊, w n) - κ*x| ≤ C*x^(1-δ)

def residual (w : ℕ → ℝ) (κ : ℝ) (x : ℝ) : ℂ :=
  ((∑ n ∈ Icc 1 ⌊x⌋₊, w n) - κ*x : ℝ)

def tail (w : ℕ → ℝ) (κ : ℝ) := (Set.Ioi 1).indicator (residual w κ)

def remainder (w : ℕ → ℝ) (κ : ℝ) (s : ℂ) := mellin (tail w κ) (-s)

variable {w : ℕ → ℝ} {κ δ C : ℝ}

theorem partial_bigO (hw : ∀ n, 0 ≤ w n) (hδ : 0 < δ) (hc : 0 < C)
    (err : ErrorBound w κ δ C) :
    (fun n : ℕ => ∑ k ∈ Icc 1 n, w k) =O[atTop] fun n => (n : ℝ) ^ (1 : ℝ) := by
  refine isBigO_iff.mpr ⟨κ + C, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  have one : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have bound := (abs_le.mp (err n one)).2
  rw [Nat.floor_natCast] at bound
  have pow := Real.rpow_le_rpow_of_exponent_le one (by linarith : 1-δ ≤ 1)
  rw [Real.rpow_one] at pow
  rw [Real.norm_of_nonneg (sum_nonneg fun k _ => hw k), Real.rpow_one,
    Real.norm_of_nonneg (Nat.cast_nonneg n)]
  linarith only [bound, mul_le_mul_of_nonneg_left pow hc.le]

theorem residual_measurable (hw : ∀ n, 0 ≤ w n) (κ : ℝ) : Measurable (residual w κ) := by
  have mono : Monotone (fun x : ℝ => ∑ k ∈ Icc 1 ⌊x⌋₊, w k) := by
    intro x y h
    exact sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc le_rfl (Nat.floor_mono h))
      fun k _ _ => hw k
  exact Complex.continuous_ofReal.measurable.comp
    (mono.measurable.sub (measurable_const.mul measurable_id))

theorem residual_norm (err : ErrorBound w κ δ C) {x : ℝ} (hx : 1 ≤ x) :
    ‖residual w κ x‖ ≤ C*x^(1-δ) := by
  rw [residual, Complex.norm_real, Real.norm_eq_abs]
  exact err x hx

private theorem tail_local (hw : ∀ n, 0 ≤ w n) (hδ : δ < 1) (err : ErrorBound w κ δ C) :
    LocallyIntegrableOn (tail w κ) (Set.Ioi 0) := by
  have cont : Continuous (fun x : ℝ => C*x^(1-δ)) :=
    continuous_const.mul (continuous_id.rpow_const (fun _ => Or.inr (by linarith)))
  refine (cont.continuousOn.locallyIntegrableOn measurableSet_Ioi).mono
    ((residual_measurable hw κ).indicator measurableSet_Ioi).aestronglyMeasurable ?_
  apply Eventually.of_forall
  intro x
  by_cases hx : x ∈ Set.Ioi (1 : ℝ)
  · rw [tail, Set.indicator_of_mem hx]
    exact (residual_norm err (le_of_lt hx)).trans (Real.le_norm_self _)
  rw [tail, Set.indicator_of_notMem hx, norm_zero]
  exact norm_nonneg _

theorem remainder_diff (hw : ∀ n, 0 ≤ w n) (hδ : δ < 1) (hc : 0 < C)
    (err : ErrorBound w κ δ C) {s : ℂ} (hs : 1-δ < s.re) :
    DifferentiableAt ℂ (remainder w κ) s := by
  have top : tail w κ =O[atTop] fun x : ℝ => x ^ (-(δ-1)) := by
    refine isBigO_iff.mpr ⟨C, ?_⟩
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    rw [tail, Set.indicator_of_mem hx, neg_sub]
    exact (residual_norm err hx.le).trans (mul_le_mul_of_nonneg_left (Real.le_norm_self _) hc.le)
  have bot : tail w κ =O[𝓝[>] 0] fun x : ℝ => x ^ (-((-s).re - 1)) := by
    refine isBigO_iff.mpr ⟨0, ?_⟩
    filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (zero_lt_one : (0 : ℝ) < 1))]
      with x hx
    rw [tail, Set.indicator_of_notMem (show x ∉ Set.Ioi (1 : ℝ) from not_lt_of_ge (le_of_lt hx)),
      norm_zero, zero_mul]
  have diff := mellin_differentiableAt_of_isBigO_rpow (s := -s)
    (tail_local hw hδ err) top (by rw [Complex.neg_re]; linarith) bot (by linarith)
  exact diff.comp s differentiableAt_id.neg

theorem remainder_eq (w : ℕ → ℝ) (κ : ℝ) (s : ℂ) :
    remainder w κ s =
      ∫ x in Set.Ioi (1 : ℝ), residual w κ x * (x : ℂ) ^ (-(s+1)) := by
  unfold remainder mellin tail
  have eq (x : ℝ) : (x : ℂ) ^ (-s-1) • (Set.Ioi 1).indicator (residual w κ) x =
      (Set.Ioi 1).indicator (fun t : ℝ => residual w κ t * (t : ℂ) ^ (-(s+1))) x := by
    by_cases h : x ∈ Set.Ioi (1 : ℝ)
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem h, smul_eq_mul,
        show -s-1 = -(s+1) by ring, mul_comm]
    rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, smul_zero]
  simp_rw [eq]
  rw [setIntegral_indicator measurableSet_Ioi, Set.inter_eq_right.mpr
    (Set.Ioi_subset_Ioi (zero_le_one : (0 : ℝ) ≤ 1))]

end
end RootSieve.Landau
