import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace RootSieve
open Set

private theorem slope_variation {J H : ℝ → ℝ} {K : ℝ}
    (hJ : ContinuousOn J (Ici 1))
    (hder : ∀ t : ℝ, 1 ≤ t → HasDerivWithinAt J (H t) (Ici t) t)
    (herr : ∀ t : ℝ, 1 ≤ t → |t * H t - 2 * J t| ≤ K * t)
    {x y : ℝ} (hx : 1 ≤ x) (hxy : x ≤ y) :
    |J y / y ^ 2 - J x / x ^ 2| ≤ K / x - K / y := by
  have pos {t : ℝ} (ht : x ≤ t) : 0 < t := zero_lt_one.trans_le (hx.trans ht)
  rw [← Real.norm_eq_abs]
  refine image_norm_le_of_norm_deriv_right_le_deriv_boundary'
    (f := fun t => J t / t ^ 2 - J x / x ^ 2)
    (f' := fun t => (t * H t - 2 * J t) / t ^ 3)
    (B := fun t => K / x - K / t) (B' := fun t => K / t ^ 2)
    ?_ ?_ (by simp) ?_ ?_ ?_ (right_mem_Icc.mpr hxy)
  · have hc : ContinuousOn J (Icc x y) := hJ.mono fun _ ht => hx.trans ht.1
    exact (hc.div (continuousOn_id.pow 2)
      (fun _ ht => pow_ne_zero _ (pos ht.1).ne')).sub continuousOn_const
  · intro t ht
    have ht0 := pos ht.1
    have hd := (hder t (hx.trans ht.1)).div ((hasDerivAt_id' t).pow 2).hasDerivWithinAt
      (pow_ne_zero 2 ht0.ne')
    convert hd.sub_const (J x / x ^ 2) using 1
    norm_num
    field_simp
  · exact continuousOn_const.sub (continuousOn_const.div continuousOn_id fun _ ht => (pos ht.1).ne')
  · intro t ht
    have hd := (hasDerivAt_const t K).div (hasDerivAt_id' t) (pos ht.1).ne'
    convert (hd.const_sub (K / x)).hasDerivWithinAt using 1
    simp [neg_div]
  · intro t ht
    have ht0 := pos ht.1
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos ht0 3)]
    calc
      _ ≤ K * t / t ^ 3 := div_le_div_of_nonneg_right (herr t (hx.trans ht.1)) (by positivity)
      _ = K / t ^ 2 := by field_simp

/-- The right derivative allows the summatory function in Q4 to jump at `log n`. -/
theorem log_slope {J H : ℝ → ℝ} {K : ℝ}
    (hJ : ContinuousOn J (Ici 1))
    (hder : ∀ t : ℝ, 1 ≤ t → HasDerivWithinAt J (H t) (Ici t) t)
    (herr : ∀ t : ℝ, 1 ≤ t → |t * H t - 2 * J t| ≤ K * t) :
    ∃ a : ℝ, ∀ t : ℝ, 1 ≤ t → |H t - a * t| ≤ 3 * K := by
  have hK : 0 ≤ K := by simpa using (abs_nonneg _).trans (herr 1 le_rfl)
  let S := (fun x => J x / x ^ 2 - K / x) '' Ici 1
  have upper (y : ℝ) (hy : 1 ≤ y) : J y / y ^ 2 + K / y ∈ upperBounds S := by
    rintro _ ⟨x, hx, rfl⟩
    change 1 ≤ x at hx
    rcases le_total x y with h | h
    · have hdiff := (abs_le.mp (slope_variation hJ hder herr hx h)).1
      linarith only [hdiff, div_nonneg hK (zero_le_one.trans hy)]
    · have hdiff := (abs_le.mp (slope_variation hJ hder herr hy h)).2
      linarith only [hdiff, div_nonneg hK (zero_le_one.trans hx)]
  refine ⟨2 * sSup S, fun t ht => ?_⟩
  have ht0 : 0 < t := zero_lt_one.trans_le ht
  have lower : J t / t ^ 2 - K / t ≤ sSup S :=
    le_csSup ⟨_, upper 1 le_rfl⟩ (mem_image_of_mem _ ht)
  have higher : sSup S ≤ J t / t ^ 2 + K / t :=
    csSup_le ⟨_, mem_image_of_mem _ ht⟩ (upper t ht)
  have h₁ := (abs_le.mp (herr t ht)).1
  have h₂ := (abs_le.mp (herr t ht)).2
  field_simp at lower higher
  apply abs_le.mpr
  constructor
  · apply le_of_mul_le_mul_left _ ht0
    linarith only [h₁, higher]
  · apply le_of_mul_le_mul_left _ ht0
    linarith only [h₂, lower]

end RootSieve
