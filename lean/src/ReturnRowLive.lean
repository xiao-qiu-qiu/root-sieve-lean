import ReturnRowMass

namespace RootSieve.Signed
open Real Filter Finset Polynomial Jacobsthal.Signed.Node ReturnRow
noncomputable section

private theorem live_row_aux {R : Table} {i : Bool} {h b v E : ℝ}
    (hh : 18 ≤ h) (hb : 1 ≤ bottom h) (hb' : bottom h ≤ b) (bv : b ≤ v)
    (hs : (if i then 3 else 2 : ℝ) ≤ h / v)
    (he : 0 ≤ E) (small : E * (16 * h) ≤ 0.0005) (hm : mass_estimate R h E) :
    (∑ p ∈ (band b v).filter (fun p => i = true ∨ 3 < loc h p),
      mass R p * liveFactor i (loc h p)) ≤ 0.9995 * envelope i (h / v) := by
  let P := (band b v).filter (fun p => i = true ∨ 3 < loc h p)
  let l := start i (h/v)
  let z := h/b - 1
  have hp : 0 < h := by linarith
  have bp : 0 < b := by linarith
  have vp := bp.trans_le bv
  have far : 2 ≤ l := start_ge hs
  have hloc (p : ℕ) (hP : p ∈ P) : l < loc h p ∧ loc h p ≤ z := by
    obtain ⟨hband, live⟩ := mem_filter.mp hP
    obtain ⟨_, lo, hi⟩ := mem_band.mp hband
    have lp := bp.trans_le lo
    have eq : loc h p = h/log p - 1 := by rw [loc, sub_div, div_self lp.ne']
    have low : h/v - 1 < loc h p := by
      rw [eq]
      linarith only [div_lt_div_of_pos_left hp lp hi]
    constructor
    · unfold l start
      split
      · exact low
      · next odd => exact max_lt (live.resolve_left odd) low
    · rw [eq]
      exact sub_le_sub (div_le_div_of_nonneg_left hp.le bp lo) le_rfl
  have pre (t : ℝ) (ht : t ∈ Set.Icc l z) :
      (∑ p ∈ P with loc h p ≤ t, mass R p) ≤ (∫ y in l..t, logDensity y) + E := by
    have lp : 0 < 1 + l := by linarith
    have tp : 0 < 1 + t := by linarith [ht.1]
    have startBound : bottom h ≤ h/(1+t) := by
      refine hb'.trans ((le_div_iff₀ tp).mpr ?_)
      have hi : t + 1 ≤ h/b := by have := ht.2; unfold z at this; linarith
      linarith [(le_div_iff₀ bp).mp hi]
    have ord := div_le_div_of_nonneg_left hp.le lp (add_le_add_right ht.1 1)
    have incl : P.filter (fun p => loc h p ≤ t) ⊆ band (h/(1+t)) (h/(1+l)) := by
      intro p hmem
      obtain ⟨hP, before⟩ := mem_filter.mp hmem
      obtain ⟨prime, above, _⟩ := mem_band.mp (mem_filter.mp hP).1
      have pp := bp.trans_le above
      have after := (hloc p hP).1
      unfold loc at before after
      exact mem_band.mpr ⟨prime, (div_le_iff₀ tp).mpr (by linarith [(div_le_iff₀ pp).mp before]),
        (lt_div_iff₀ lp).mpr (by linarith [(lt_div_iff₀ pp).mp after])⟩
    refine (sum_le_sum_of_subset_of_nonneg incl (fun p _ _ => mass_nonneg R p)).trans
      ((hm _ _ startBound ord).trans_eq ?_)
    rw [density_integral far ht.1, log_div hp.ne' lp.ne', log_div hp.ne' tp.ne']
    ring
  rcases P.eq_empty_or_nonempty with empty | ⟨p, hP⟩
  · change (∑ p ∈ P, mass R p * liveFactor i (loc h p)) ≤ _
    rw [empty, sum_empty]
    exact mul_nonneg (by norm_num) (envelope_pos _ _).le
  have ord := (hloc p hP).1.le.trans (hloc p hP).2
  have q := Jacobsthal.Abel.weighted_le (weight := mass R) (loc := loc h) (atoms := P)
    ord (fun p hp' => ⟨(hloc p hp').1.le, (hloc p hp').2⟩) (fun p _ => mass_nonneg R p) he
    (density_continuous far) (fun t ht => div_nonneg zero_le_one (by linarith [ht.1]))
    (liveFactor_continuous i far) (fun _ ht => (liveFactor_positive _ (by linarith [ht.1])).le)
    (liveFactor_decreases i far) pre
  have sh := div_le_self hp.le (hb.trans (hb'.trans bv))
  have err := mul_le_mul_of_nonneg_left (live_start_bound hs hh sh) he
  rw [← mul_assoc] at err
  have err' := err.trans (mul_le_mul_of_nonneg_right small (envelope_pos _ _).le)
  refine q.trans ((add_le_add (live_integral_bound hs ord) err').trans_eq ?_)
  ring

theorem return_row {f : ℤ[X]} (hf : NoFixedPrime f) (q1 : BandQ1 (fun p => (rootsAt f p).card)) :
    ∀ᶠ h : ℝ in atTop, ∀ (R : Table) (i : Bool) (b v : ℝ), Full f R → bottom h ≤ b → b ≤ v →
      (if i then 3 else 2 : ℝ) * v ≤ h →
      (∑ p ∈ (band b v).filter (fun p : ℕ => i = true ∨ 3 < (h - log p) / log p),
        (R p).card * (weight h p * budget (!i) b (h - log p) (log p))) ≤
        0.9995 * budget i b h v := by
  filter_upwards [estimates hf q1] with h hx R i b v full hb bv margin
  obtain ⟨hh, h1, E, he, small, _, hm⟩ := hx
  have bp : 0 < b := by linarith
  have vp := bp.trans_le bv
  have hp : 0 < h := by linarith
  have hs := (le_div_iff₀ vp).mpr margin
  have vh : 2 * v ≤ h := by split_ifs at margin <;> linarith
  conv_rhs => rw [budget, mul_left_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (live_row_aux hh h1 hb bv hs he small (hm R full)) (by positivity))
  rw [mul_sum]
  refine le_of_eq (sum_congr rfl fun p hp' => ?_)
  obtain ⟨_, lo, hi⟩ := mem_band.mp (mem_filter.mp hp').1
  exact live_reweight R i bp (bp.trans_le lo) (by linarith)

end
end RootSieve.Signed
