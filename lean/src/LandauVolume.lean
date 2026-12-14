import Mathlib.NumberTheory.NumberField.Ideal.Asymptotics

/-!
Quantitative variants of the logarithmic boxes in mathlib's
`NumberTheory.NumberField.CanonicalEmbedding.NormLeOne` (Xavier Roblot, Apache 2.0).
-/

noncomputable section
namespace RootSieve.Landau
open Finset Module NumberField NumberField.InfinitePlace NumberField.mixedEmbedding
  NumberField.Units dirichletUnitTheorem fundamentalCone MeasureTheory ENNReal
open scoped Classical

variable (K : Type*) [Field K] [NumberField K]

def box (e : ℝ) : Set (realSpace K) :=
  Set.univ.pi fun w => if w = w₀ then Set.Iic e else Set.Ico (-e) (1 + e)

def sector (e : ℝ) : Set (mixedSpace K) :=
  normAtAllPlaces ⁻¹' expMapBasis '' box K e

theorem sector_zero : sector K 0 = normLeOne K := by
  simp [sector, box, normLeOne_eq_preimage, paramSet]

theorem measurable_box (e : ℝ) : MeasurableSet (box K e) := by
  refine MeasurableSet.univ_pi fun _ => ?_
  split_ifs
  · exact measurableSet_Iic
  · exact measurableSet_Ico

theorem measurable_sector (e : ℝ) : MeasurableSet (sector K e) := by
  exact MeasurableSet.preimage (MeasurableSet.image_of_continuousOn_injOn (measurable_box K e)
    (continuous_expMapBasis K).continuousOn (injective_expMapBasis K).injOn)
    (continuous_normAtAllPlaces K).measurable

def rank (K : Type*) [Field K] [NumberField K] :=
  ((univ : Finset (InfinitePlace K)).erase w₀).card

theorem box_integral (e : ℝ) {n : ℕ} (hn : 0 < n) :
    ∫⁻ (x : realSpace K) in box K e, .ofReal (Real.exp (x w₀ * n)) =
      .ofReal (Real.exp ((n : ℝ) * e)) / (n : ℝ≥0∞) *
        (.ofReal (1 + e - -e)) ^ rank K := by
  have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [volume_pi, box, Measure.restrict_pi_pi, lintegral_eq_lmarginal_univ 0,
    lmarginal_erase' _ (by fun_prop) (Finset.mem_univ w₀), ite_eq_left rfl]
  simp_rw [Function.update_self, lmarginal, lintegral_const, Measure.pi_univ,
    ite_eq_right (Finset.ne_of_mem_erase (Subtype.prop _)), Measure.restrict_apply_univ,
    Real.volume_Ico, prod_const, card_univ, mul_comm _ (n : ℝ)]
  rw [← ofReal_integral_eq_lintegral_ofReal
    (integrableOn_exp_mul_Iic hn _), integral_exp_mul_Iic hn, ofReal_div_of_pos hn,
    ofReal_natCast]
  · rw [Fintype.card_coe, rank]
  · filter_upwards with _ using Real.exp_nonneg _

def shape (e : ℝ) : ℝ :=
  2 ^ nrRealPlaces K * (2 * Real.pi) ^ nrComplexPlaces K *
    ((2 : ℝ)⁻¹ ^ nrComplexPlaces K * regulator K * (finrank ℚ K : ℝ) *
      (Real.exp ((finrank ℚ K : ℝ) * e) / (finrank ℚ K : ℝ) *
        (1 + e - -e) ^ rank K))

theorem sector_volume (e : ℝ) (he : 0 ≤ 1 + e - -e) :
    volume (sector K e) = .ofReal (shape K e) := by
  have key : normAtAllPlaces ⁻¹' normAtAllPlaces '' sector K e = sector K e :=
    Set.preimage_image_preimage
  rw [volume_eq_two_pow_mul_two_pi_pow_mul_integral key (measurable_sector K e),
    sector, normAtAllPlaces_image_preimage_expMapBasis,
    setLIntegral_expMapBasis_image (measurable_box K e) (by fun_prop)]
  simp_rw [ENNReal.inv_mul_cancel_right
    (Finset.prod_ne_zero_iff.mpr fun _ _ => ofReal_ne_zero_iff.mpr (expMapBasis_pos _ _))
    (prod_ne_top fun _ _ => ofReal_ne_top)]
  have fp : 0 < (finrank ℚ K : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  have rp := regulator_pos K
  rw [box_integral K e Module.finrank_pos, shape]
  simp (disch := positivity) only [ofReal_pow he,
    ofReal_div_of_pos fp, ofReal_inv_of_pos zero_lt_two, ofReal_ofNat, ofReal_natCast,
    ofReal_mul, ofReal_pow]

theorem shape_pos (e : ℝ) (he : 0 < 1 + e - -e) : 0 < shape K e := by
  have fp : 0 < (finrank ℚ K : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  have rp := regulator_pos K
  unfold shape
  positivity

theorem shape_lipschitz :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ e : ℝ, |e| ≤ 1 → |shape K e - shape K 0| ≤ C * |e| := by
  have smooth : ContDiffOn ℝ 1 (shape K) (Set.Icc (-1) 1) := by
    unfold shape
    fun_prop
  obtain ⟨C, hC⟩ := smooth.exists_lipschitzOnWith (by decide) (convex_Icc _ _) isCompact_Icc
  refine ⟨C, C.coe_nonneg, fun e he => ?_⟩
  simpa only [Real.dist_eq, sub_zero] using
    hC.dist_le_mul e (abs_le.mp he) 0 (by norm_num)

end RootSieve.Landau
