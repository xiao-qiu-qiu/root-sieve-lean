import ReturnRowLive

namespace RootSieve.Signed
open Real Filter Finset Polynomial ReturnRow

/-- A return is only possible on the negative side, with h/v at most four. -/
theorem return_charge {f : ℤ[X]} (hf : NoFixedPrime f)
    (q1 : BandQ1 (fun p => (rootsAt f p).card)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ h : ℝ in atTop, ∀ (R : Table) (i : Bool) (b v : ℝ),
      Full f R → bottom h ≤ b → b ≤ v → (if i then 3 else 2 : ℝ) * v ≤ h →
      (∑ p ∈ (band b v).filter (fun p : ℕ => ¬(i = true ∨ 3 < (h - log p) / log p)),
        (R p).card * (weight h p * (b / (h - log p)) ^ (1.04 : ℝ))) ≤
        C * budget i b h v := by
  have ec := envelope_pos false 4
  refine ⟨32 / envelope false 4, by positivity, ?_⟩
  filter_upwards [estimates hf q1] with h hx R i b v full hb bv margin
  obtain ⟨hh, h1, E, _, _, hE, hm⟩ := hx
  have bp : 0 < b := by linarith
  have hp : 0 < h := by linarith
  have vp := bp.trans_le bv
  have vh : 2 * v ≤ h := by split_ifs at margin <;> linarith
  let P := (band b v).filter (fun p : ℕ => ¬(i = true ∨ 3 < (h - log p) / log p))
  let u := max b (h / 4)
  have up : 0 < u := bp.trans_le (le_max_left _ _)
  have incl : P ⊆ band u v := by
    intro p hmem
    obtain ⟨hband, stop⟩ := mem_filter.mp hmem
    obtain ⟨prime, lo, hi⟩ := mem_band.mp hband
    have cut := (div_le_iff₀ (bp.trans_le lo)).mp (le_of_not_gt fun lt => stop (Or.inr lt))
    exact mem_band.mpr ⟨prime, max_le lo (by linarith), hi⟩
  change (∑ p ∈ P, (R p).card * (weight h p * (b / (h - log p)) ^ (1.04 : ℝ))) ≤ _
  rcases P.eq_empty_or_nonempty with empty | ⟨q, hq⟩
  · rw [empty, sum_empty, budget]
    have := envelope_pos i (h/v)
    positivity
  have odd : i ≠ true := fun htrue => (mem_filter.mp hq).2 (Or.inl htrue)
  obtain ⟨_, lq, uq⟩ := mem_band.mp (incl hq)
  have uv := lq.trans uq.le
  have lower : h / 4 ≤ u := le_max_right _ _
  have eq : envelope i (h/v) = envelope false 4 := by
    have le : h/v - 1 ≤ 3 := by
      have : h/v ≤ 4 := (div_le_iff₀ vp).mpr (by linarith)
      linarith
    simp only [envelope, ite_eq_right odd, Bool.false_eq_true, ite_false,
      Jacobsthal.Tilt.Hneg, Jacobsthal.Drift.Hminus, max_eq_left le,
      max_eq_left (by norm_num : (4 : ℝ) - 1 ≤ 3)]
  have hmass : ∑ p ∈ P, mass R p ≤ 2 := by
    refine (sum_le_sum_of_subset_of_nonneg incl (fun p _ _ => mass_nonneg R p)).trans
      ((hm R full u v (hb.trans (le_max_left _ _)) uv).trans ?_)
    have hlog := log_le_log vp (show v ≤ 2 * u by linarith)
    rw [log_mul (by norm_num) up.ne'] at hlog
    linarith [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  calc
    _ ≤ (b/h) ^ (1.04 : ℝ) * ((∑ p ∈ P, mass R p) * 16) := by
      rw [sum_mul, mul_sum]
      apply sum_le_sum
      intro p hmem
      obtain ⟨_, lo, hi⟩ := mem_band.mp (incl hmem)
      have lp := up.trans_le lo
      have x1 : 1 ≤ loc h p := (le_div_iff₀ lp).mpr (by linarith)
      rw [reweight R bp lp (by linarith)]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (power_bound x1) (mass_nonneg _ _)) (by positivity)
    _ ≤ (b/h) ^ (1.04 : ℝ) * (2 * 16) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hmass (by norm_num)) (by positivity)
    _ = _ := by
      rw [budget, eq]
      field_simp
      ring

end RootSieve.Signed
