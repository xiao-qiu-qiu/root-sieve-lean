import CubeRestart

namespace RootSieve.Signed
open Real Filter Polynomial Finset

private theorem cube_mass {f : ℤ[X]} (hf : NoFixedPrime f)
    (q1 : BandQ1 (fun p => (rootsAt f p).card)) :
    ∀ᶠ h : ℝ in atTop, log 2 / 2 ≤
      ∑ p ∈ band (h / 4) (h / 2), (rootsAt f p).card / (p : ℝ) := by
  obtain ⟨C, _, mass⟩ := band_mass _ f.natDegree (fun _ hp => (local_bounds hf hp).1) q1 1
  obtain ⟨Y, hY⟩ := eventually_atTop.mp mass
  have lp : 0 < log 2 := log_pos (by norm_num)
  filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_ge_atTop (4 * Y),
    eventually_ge_atTop (8 * C / log 2)] with h hh hy hc
  have estimate := hY (h / 4) (by linarith only [hy]) (h / 2) (by linarith only [hh])
  rw [← band_eq, pow_one, ← log_div (by positivity) (by positivity),
    show h / 2 / (h / 4) = 2 by field_simp; norm_num] at estimate
  have err : C / (h / 4) ≤ log 2 / 2 := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [(div_le_iff₀ lp).mp hc]
  linarith only [(abs_le.mp estimate).1, err]

theorem cube_band_gain {f : ℤ[X]} (hf : NoFixedPrime f)
    (q1 : BandQ1 (fun p => (rootsAt f p).card)) {a : ℝ} (ha : 0 < a) (gain : CubeGain f a) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ h : ℝ in atTop, ∀ (R : Table) (m : ℕ),
      Full f R → RealFrame m h →
      D * log h ^ 2 ≤ ∑ p ∈ band (h / 4) (h / 2), ∑ x ∈ R p, weight h p *
        defect profile a true (child R p x) (width m p x) (h - log p) (log p) := by
  obtain ⟨B, hb, lower⟩ := cube_child_gain ha gain
  have lp : 0 < log 2 := log_pos (by norm_num)
  refine ⟨log 2 / 2 * B, by positivity, ?_⟩
  filter_upwards [cube_mass hf q1, lower, eventually_gt_atTop (0 : ℝ)]
    with h mass hB hh R m full frame
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_right mass (by positivity : 0 ≤ B * log h ^ 2)).trans ?_
  rw [sum_mul]
  apply sum_le_sum
  intro p hmem
  obtain ⟨hp, hlo, hhi⟩ := mem_band.mp hmem
  have pp : 0 < log p := by linarith only [hh, hlo]
  have td : 0 < h - log p := by linarith only [hh, hhi]
  have wt : 1 / (p : ℝ) ≤ weight h p := by
    have r : 1 ≤ h / (h - log p) := (one_le_div td).mpr (sub_le_self _ pp.le)
    exact div_le_div_of_nonneg_right (one_le_pow₀ r) (Nat.cast_nonneg _)
  have eq : ((rootsAt f p).card / (p : ℝ)) * (B * log h ^ 2) =
      ∑ _x ∈ R p, 1 / (p : ℝ) * (B * log h ^ 2) := by
    rw [sum_const, nsmul_eq_mul, full p hp]
    ring
  rw [eq]
  refine sum_le_sum fun x _ => mul_le_mul wt ?_ (by positivity) (by unfold weight; positivity)
  exact hB _ _ _ _ (pull_full full _ _) (frame.child hp x)
    (by linarith only [hhi]) ((one_le_div pp).mpr (by linarith only [hhi]))
    ((div_le_iff₀ pp).mpr (by linarith only [hlo]))

end RootSieve.Signed
