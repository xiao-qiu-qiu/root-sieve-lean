import ReturnBalanceDiff

namespace RootSieve.Signed
open Real Filter Finset Polynomial

/-- Use the same prime interval at both heights, including b = bottom h. -/
theorem balance_main_bound {f : ℤ[X]} (hf : NoFixedPrime f)
    (q1 : BandQ1 (fun p => (rootsAt f p).card)) (N : ℕ) :
    ∀ᶠ h : ℝ in atTop, ∀ (R : Table) (i : Bool) (b v t : ℝ), Full f R →
      bottom h ≤ b → b ≤ v → 2*v ≤ h → h ≤ t → t ≤ 2*h →
      |mainError profile i R t b v| ≤ 1 / h ^ N := by
  obtain ⟨C, hc, hC⟩ := weighted_band_mass _ f.natDegree (fun _ hp => (local_bounds hf hp).1)
    q1 (2 * (N + 3))
  obtain ⟨Y, hy⟩ := eventually_atTop.mp hC
  filter_upwards [bottom_square, eventually_gt_atTop (0 : ℝ), eventually_ge_atTop (Y^2),
    eventually_ge_atTop (16*C)] with h hb hp hY hbig R i b v t full lo bv vh ht th
  have bp := hb.1.trans_le lo
  have sq := hb.2.trans (pow_le_pow_left₀ hb.1.le lo 2)
  have yb : Y ≤ b := by nlinarith
  have disc (y : ℝ) (hmem : y ∈ Set.Icc b v) :
      |(∑ p ∈ band y v, atom R p) - (1/y - 1/v)| ≤ C / h^(N+3) := by
    have eq : (∑ p ∈ band y v, atom R p) = ∑ p ∈ band y v,
        ((rootsAt f p).card : ℝ) / p / log p := by
      apply sum_congr rfl
      intro p hmem
      rw [atom, full p (mem_band.mp hmem).1]
    rw [eq, band_eq]
    apply (hy y (yb.trans hmem.1) v hmem.2).trans
    rw [pow_mul]
    exact div_le_div_of_nonneg_left hc.le (by positivity)
      (pow_le_pow_left₀ hp.le (sq.trans (pow_le_pow_left₀ bp.le hmem.1 2)) _)
  refine (main_error_le R i bp bv (vh.trans ht) (by positivity) disc).trans ?_
  have tp := hp.trans_le ht
  calc
    _ ≤ 4 * (2*h)^2 * (C / h^(N+3)) := by gcongr
    _ ≤ _ := by
      rw [pow_add]
      field_simp
      linarith

theorem balance_mass_bound {f : ℤ[X]} (hf : NoFixedPrime f)
    (q1 : BandQ1 (fun p => (rootsAt f p).card)) :
    ∀ᶠ h : ℝ in atTop, ∀ (R : Table) (b v : ℝ), Full f R →
      bottom h ≤ b → b ≤ v → 2*v ≤ h →
      ∑ p ∈ band b v, (R p).card * weight h p ≤ 8*h := by
  obtain ⟨C, _, hC⟩ := band_mass _ f.natDegree (fun _ hp => (local_bounds hf hp).1) q1 0
  obtain ⟨Y, hy⟩ := eventually_atTop.mp hC
  filter_upwards [bottom_square, eventually_ge_atTop (1 : ℝ), eventually_ge_atTop (Y^2),
    eventually_ge_atTop C] with h hb hh hY hbig R b v full lo bv vh
  have bp := hb.1.trans_le lo
  have sq := hb.2.trans (pow_le_pow_left₀ hb.1.le lo 2)
  have yb : Y ≤ b := by nlinarith
  have b1 : 1 ≤ b := by nlinarith
  have mass := (abs_le.mp (hy b yb v bv)).2
  rw [pow_zero, div_one, ← band_eq] at mass
  calc
    _ ≤ 4 * ∑ p ∈ band b v, ((rootsAt f p).card : ℝ) / p := by
      rw [mul_sum]
      apply sum_le_sum
      intro p hm
      obtain ⟨prime, _, hi⟩ := mem_band.mp hm
      have gap : 0 < h - log p := by linarith
      have ratio : h / (h - log p) ≤ 2 := (div_le_iff₀ gap).mpr (by linarith)
      have sq' : (h / (h - log p))^2 ≤ 4 := by
        exact (pow_le_pow_left₀ (div_nonneg (zero_le_one.trans hh) gap.le) ratio 2).trans_eq
          (by norm_num)
      rw [full p prime, weight, ← mul_div_assoc, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right ((mul_le_mul_of_nonneg_left sq' (Nat.cast_nonneg _)).trans_eq
        (mul_comm ..)) (Nat.cast_nonneg _)
    _ ≤ _ := by linarith only [mass, log_nonneg b1, log_le_sub_one_of_pos (bp.trans_le bv),
        hbig, vh, hh]

theorem balance_rate {h b : ℝ} (hp : 0 < h) (hb : 0 < bottom h) (lo : bottom h ≤ b) :
    1 / h ^ 1010 ≤ exp (-1.01 * (h / b)) := by
  have cmp := div_le_div_of_nonneg_left hp.le hb lo
  have eq : h / bottom h = 1000 * log h := by
    unfold bottom
    rw [div_div_eq_mul_div, mul_div_cancel_left₀ _ hp.ne']
  rw [show 1 / h ^ 1010 = exp (-((1010 : ℕ) * log h)) by
    rw [exp_neg, exp_nat_mul, exp_log hp, one_div], exp_le_exp]
  norm_num
  linarith

end RootSieve.Signed
