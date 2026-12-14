import CubeBand

namespace RootSieve.Signed
open Real Filter Polynomial Finset AnalyticNumberTheory.SieveMethods

private theorem lower_model_zero {h : ℝ} (hh : 0 < h) :
    model profile false h (h / 2) = 0 := by
  have ratio : h / (h / 2) = 2 := by field_simp
  have zero : linearSieveProfile false 2 = 0 :=
    (linearSieve_initial (show max 1 (2 : ℝ) ∈ Set.Icc (1 : ℝ) 2 by norm_num)).2
  rw [model, profile, ratio, zero, mul_zero, mul_zero, mul_zero]

private theorem shifted_count (R : Table) (b : ℤ) {m : ℕ} (hm : 0 < (m : ℝ)) :
    count (pull R b 1) m (log m / 2) ≤ (survivors R b m).card := by
  classical
  apply card_le_card
  intro i hi
  obtain ⟨hir, free⟩ := mem_filter.mp hi
  refine mem_filter.mpr ⟨hir, fun p hp hpm hit' => ?_⟩
  apply free p hp
  · rw [Nat.lt_ceil]
    apply lt_of_pow_lt_pow_left₀ 2 (exp_pos _).le
    rw [sq (exp _), ← exp_add, add_halves, exp_log hm]
    exact_mod_cast hpm
  · exact (pull_hit_iff (Nat.coprime_one_left p)).mpr (by simpa only [one_mul] using hit')

theorem sqrt_of_cube {f : ℤ[X]} (hf : NoFixedPrime f)
    (q1 : BandQ1 (fun p => (rootsAt f p).card)) {a : ℝ} (ha : 0 < a)
    (q5 : ∃ K : ℝ, 0 < K ∧ ∀ᶠ h : ℝ in atTop, ∀ (R : Table) (m : ℕ) (i : Bool) (v : ℝ),
      Full f R → RealFrame m h → bottom h ≤ v → v ≤ h →
      -(K * exp (-1.01 * max (h / v) 3)) ≤ defect profile a i R m h v)
    (gain : CubeGain f a) : ∃ A : ℝ, 0 < A ∧ SqrtLower f A := by
  obtain ⟨K, hk, edge⟩ := q5
  obtain ⟨D, hd, bandGain⟩ := cube_band_gain hf q1 ha gain
  have endpoint : ∀ᶠ h : ℝ in atTop, ∀ (R : Table) (m : ℕ), Full f R → RealFrame m h →
      D / 2 * log h ^ 2 ≤ a * cost h * count R m (h / 2) := by
    filter_upwards [edge, bandGain, transfer_error hf q1 0, eventually_gt_atTop (0 : ℝ),
      tendsto_log_atTop.eventually (eventually_ge_atTop (2 * (K + 1) / D + 1))]
      with h he hg herr hh hlog R m full frame
    have large : 1 ≤ log h := by linarith only [hlog, show 0 < 2 * (K + 1) / D by positivity]
    have small : bottom h ≤ h / 4 := by
      exact div_le_div_of_nonneg_left hh.le (by norm_num) (by linarith only [large])
    have half : h / 4 ≤ h / 2 := by linarith only [hh]
    have start := he R m false (h / 4) full frame small (by linarith only [hh])
    have emax : exp (-1.01 * max (h / (h / 4)) 3) ≤ 1 :=
      exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by norm_num)
        ((by norm_num : (0 : ℝ) ≤ 3).trans (le_max_right _ _)))
    have init : -K ≤ defect profile a false R m h (h / 4) :=
      (neg_le_neg (mul_le_of_le_one_right hk.le emax)).trans start
    have error := (abs_le.mp (herr R false (h / 4) (h / 2) full small half
      (by linarith only [hh]))).1
    rw [pow_zero, div_one] at error
    have absorb : 2 * (K + 1) ≤ log h ^ 2 * D := by
      rw [← div_le_iff₀ hd]
      nlinarith only [large, hlog]
    have trans := transfer profile a false R m half (show h / 2 ≤ h by linarith only [hh])
    rw [show defect profile a false R m h (h / 2) = a * cost h * count R m (h / 2) by
      simp [defect, sign, lower_model_zero hh]] at trans
    simp only [Bool.not_false] at trans
    linarith only [init, hg R m full frame, error, absorb, trans]
  refine ⟨D / 2 / a, by positivity, ?_⟩
  have logs : Tendsto (fun m : ℕ => log m) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [logs.eventually endpoint, eventually_gt_atTop (1 : ℕ)] with m bound hm R b full
  have hm' : 1 < (m : ℝ) := by exact_mod_cast hm
  have mp := zero_lt_one.trans hm'
  have lp := log_pos hm'
  have frame : RealFrame m (log m) := ⟨0, by norm_num, le_rfl, by simp [exp_log mp]⟩
  have main := bound (pull R b 1) m (pull_full full b 1) frame
  rw [cost, exp_log mp] at main
  refine le_trans ?_ (Nat.cast_le.mpr (shifted_count R b mp))
  field_simp at main ⊢
  linarith only [main]

end RootSieve.Signed
