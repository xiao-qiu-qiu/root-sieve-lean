import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

namespace RootSieve
open Set

/-- A relative error in the Q4 identity already forces linear growth. -/
theorem log_growth {J H : ℝ → ℝ} {K : ℝ} (hk : 0 ≤ K)
    (hJ : ContinuousOn J (Ici 1))
    (hder : ∀ t : ℝ, 1 ≤ t → HasDerivWithinAt J (H t) (Ici t) t)
    (hH : Monotone H)
    (herr : ∀ t : ℝ, 1 ≤ t → |t * H t - 2 * J t| ≤ K * H t) :
    ∃ B : ℝ, ∀ t : ℝ, 1 ≤ t → H t ≤ B * t := by
  have hbase : 1 ≤ K + 1 := le_add_of_nonneg_left hk
  have bound (x : ℝ) (hx : 1 ≤ x) : (x - K) * H x ≤ 2 * J x := by
    linarith only [(abs_le.mp (herr x hx)).2]
  have pos {x : ℝ} (hx : K + 1 ≤ x) : 0 < x - K := by linarith only [hx]
  refine ⟨2 * |J (K + 1)|, fun t ht => ?_⟩
  rcases le_total t (K + 1) with h | h
  · calc
      H t ≤ H (K + 1) := hH h
      _ ≤ 2 * |J (K + 1)| := by
        linarith only [bound (K + 1) hbase, le_abs_self (J (K + 1))]
      _ ≤ _ := le_mul_of_one_le_right (by positivity) ht
  -- The derivative of J(x)/(x-K)² is nonpositive beyond the base point.
  have ratio : J t / (t - K) ^ 2 ≤ J (K + 1) := by
    refine image_le_of_deriv_right_le_deriv_boundary
      (f := fun x => J x / (x - K) ^ 2)
      (f' := fun x => ((x - K) * H x - 2 * J x) / (x - K) ^ 3)
      (B := fun _ => J (K + 1)) (B' := fun _ => 0)
      ?_ ?_ (by simp) continuousOn_const
      (fun x _ => (hasDerivAt_const x _).hasDerivWithinAt) ?_ (right_mem_Icc.mpr h)
    · have hc : ContinuousOn J (Icc (K + 1) t) := hJ.mono fun _ hx => hbase.trans hx.1
      exact hc.div ((continuousOn_id.sub continuousOn_const).pow 2)
        fun _ hx => pow_ne_zero _ (pos hx.1).ne'
    · intro x hx
      have hx0 := pos hx.1
      have hd := (hder x (hbase.trans hx.1)).div
        (((hasDerivAt_id' x).sub_const K).pow 2).hasDerivWithinAt (pow_ne_zero 2 hx0.ne')
      convert hd using 1
      norm_num
      field_simp
    · intro x hx
      exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (bound x (hbase.trans hx.1)))
        (pow_pos (pos hx.1) 3).le
  have ht0 := pos h
  have hJt := (div_le_iff₀ (pow_pos ht0 2)).mp (ratio.trans (le_abs_self _))
  calc
    H t ≤ 2 * |J (K + 1)| * (t - K) := by
      apply le_of_mul_le_mul_left _ ht0
      linarith only [bound t ht, hJt]
    _ ≤ _ := mul_le_mul_of_nonneg_left (sub_le_self t hk) (by positivity)

end RootSieve
