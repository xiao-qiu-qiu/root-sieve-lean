import Boundary
import CubeRestart

namespace RootSieve.Signed
open Real Finset Filter Polynomial

noncomputable def energy (a K : ℝ) (R : Table) (X : ℕ) :=
  K + 1 + defect profile a true R X (log X) (log X / 3)

private theorem restart_cost {a : ℝ} (ha : 0 < a) :
    ∀ᶠ h : ℝ in atTop, a * cost h ≤ 1 / h ^ 2 := by
  have decay := ((isLittleO_pow_exp_atTop (n := 4)).const_mul_left a).bound one_pos
  filter_upwards [decay, eventually_gt_atTop (0 : ℝ)] with h bound hp
  simp only [one_mul, Real.norm_eq_abs, abs_of_pos (exp_pos _),
    abs_of_pos (show 0 < a * h ^ 4 by positivity)] at bound
  rw [cost, ← mul_div_assoc, div_le_div_iff₀ (exp_pos h) (sq_pos_of_pos hp)]
  linarith only [bound]

theorem energy_rows {f : ℤ[X]} (hf : NoFixedPrime f)
    (q1 : BandQ1 (fun p => (rootsAt f p).card)) {a D : ℝ} (ha : 0 < a)
    (asym : ∀ t : ℝ, 1 ≤ t → |sqSum (ratio f) (exp t) - a * t| ≤ D) :
    ∃ K : ℝ, 0 < K ∧
      (∀ᶠ X : ℕ in atTop, ∀ R : Table, Full f R → 1 ≤ energy a K R X) ∧
      (∀ᶠ h : ℝ in atTop, ∀ (R : Table) (m : ℕ) (i : Bool) (b v : ℝ), Full f R →
        RealFrame m h → bottom h ≤ b → b ≤ v → 2*v ≤ h →
        (∑ p ∈ band b v, ∑ x ∈ R p, weight h p * defect profile a (!i)
          (child R p x) (width m p x) (h-log p) (log p)) ≤
          defect profile a i R m h v + (K+1)*exp (-1.01 * (h/b))) ∧
      (∀ᶠ h : ℝ in atTop, ∀ (R : Table) (m : ℕ) (b v : ℝ), RealFrame m h →
        1 ≤ b → b ≤ v → v ≤ h → h ≤ 3*v →
        energy a K R (⌈exp h⌉₊-1) ≤ K+1 + defect profile a true R m h v +
          (b/h) ^ (1.04 : ℝ)) := by
  obtain ⟨K, hk, bd⟩ := boundary hf q1 ha asym
  refine ⟨K, hk, ?_, ?_, ?_⟩
  · have grows : Tendsto (fun X : ℕ => log X) atTop atTop :=
      tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    filter_upwards [grows.eventually bd, grows.eventually (tendsto_log_atTop.eventually_ge_atTop 1),
      grows.eventually_gt_atTop 0, eventually_gt_atTop (0 : ℕ)] with X bound hl hp hx R full
    have xp : 0 < (X : ℝ) := by exact_mod_cast hx
    have frame : RealFrame X (log X) := ⟨0, by norm_num, le_rfl, by simp [exp_log xp]⟩
    have cut : bottom (log X) ≤ log X / 3 := by
      unfold bottom
      exact div_le_div_of_nonneg_left hp.le (by norm_num) (by linarith)
    have low := bound R X true _ full frame cut (by linarith)
    have small := exp_le_one_iff.mpr (show -1.01 * max (log X / (log X / 3)) 3 ≤ 0 by
      linarith [le_max_right (log X / (log X / 3)) (3 : ℝ)])
    unfold energy
    linarith only [low, mul_le_of_le_one_right hk.le small]
  · filter_upwards [bd, transfer_error hf q1 1500, bottom_square, eventually_ge_atTop (16 : ℝ)]
      with h bound err hb hh R m i b v full frame lo bv vh
    have bp := hb.1.trans_le lo
    have top : v ≤ h := by linarith
    have low := bound R m i b full frame lo (bv.trans top)
    have rem := (abs_le.mp ((err R i b v full lo bv vh).trans (rate_lower hh lo bp))).1
    have small : rate h b ≤ exp (-1.01 * (h / b)) :=
      exp_le_exp.mpr (mul_le_mul_of_nonpos_left (le_max_left ..) (by norm_num))
    change -(K * rate h b) ≤ _ at low
    rw [transfer profile a i R m bv top]
    linarith only [low, rem, mul_le_mul_of_nonneg_left small (by positivity : 0 ≤ K+1)]
  · filter_upwards [cube_restart ha, restart_cost ha] with h restart costle R m b v frame hb bv vh hv
    have bp := zero_lt_one.trans_le hb
    have vp := bp.trans_le bv
    have hp := vp.trans_le vh
    have step := restart R m v frame ((one_le_div vp).mpr vh) ((div_le_iff₀ vp).mpr hv)
    have small : 1 / h ^ 2 ≤ (b/h) ^ (1.04 : ℝ) := by
      calc
        _ ≤ (b/h) ^ 2 := by
          rw [div_pow]
          exact div_le_div_of_nonneg_right (one_le_pow₀ hb) (sq_nonneg h)
        _ ≤ _ := by
          rw [← rpow_two]
          exact rpow_le_rpow_of_exponent_ge (div_pos bp hp)
            ((div_le_one hp).mpr (bv.trans vh)) (by norm_num)
    unfold energy
    dsimp only at step
    linarith only [step, costle, small]

end RootSieve.Signed
