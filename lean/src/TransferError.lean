import ProfileQuadrature
import BandMass
import QuadraticSieve

namespace RootSieve.Signed
open Real Finset Filter Polynomial

theorem band_eq (u v : ℝ) : band u v =
    (Nat.primesLE ⌊exp v⌋₊).filter (fun p : ℕ => exp u ≤ (p : ℝ) ∧ (p : ℝ) < exp v) := by
  ext p
  simp only [band, mem_filter, mem_Ico, Nat.ceil_le, Nat.lt_ceil, Nat.mem_primesLE]
  exact ⟨fun h => ⟨⟨Nat.le_floor h.1.2.le, h.2⟩, h.1⟩, fun h => ⟨h.2, h.1.2⟩⟩

theorem quadratic_bandQ1 : BandQ1 (fun p => (rootsAt (X ^ 2 + 1) p).card) := by
  intro A
  refine ⟨3, by norm_num, ?_⟩
  simpa only [rootTheta, rpow_natCast] using quadratic_q1 A

noncomputable def bottom (h : ℝ) := h / (1000 * log h)

theorem bottom_square : ∀ᶠ h : ℝ in atTop, 0 < bottom h ∧ h ≤ bottom h ^ 2 := by
  have tend := ((isLittleO_pow_exp_pos_mul_atTop 2 zero_lt_one).const_mul_left
    (1000000 : ℝ)).bound one_pos
  filter_upwards [eventually_gt_atTop (1 : ℝ), tendsto_log_atTop.eventually tend] with h hh hs
  have hp := zero_lt_one.trans hh
  have lp := log_pos hh
  simp only [one_mul, exp_log hp, Real.norm_eq_abs, abs_of_pos hp,
    abs_of_nonneg (show 0 ≤ 1000000 * log h ^ 2 by positivity)] at hs
  unfold bottom
  refine ⟨by positivity, ?_⟩
  rw [div_pow, le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left hs hp.le]

theorem transfer_error {f : ℤ[X]} (hf : NoFixedPrime f)
    (q1 : BandQ1 (fun p => (rootsAt f p).card)) (N : ℕ) :
    ∀ᶠ h : ℝ in atTop, ∀ (R : Table) (i : Bool) (u v : ℝ), Full f R →
      bottom h ≤ u → u ≤ v → 2*v ≤ h → |mainError profile i R h u v| ≤ 1 / h ^ N := by
  obtain ⟨C, hc, hC⟩ := weighted_band_mass _ f.natDegree (fun _ hp => (local_bounds hf hp).1)
    q1 (2 * (N + 3))
  obtain ⟨Y, hy⟩ := eventually_atTop.mp hC
  filter_upwards [bottom_square, eventually_gt_atTop (0 : ℝ), eventually_ge_atTop (Y^2),
    eventually_ge_atTop (4*C)] with h hb hpos hY hbig R i u v full hu uv vh
  have up := hb.1.trans_le hu
  have sq := hb.2.trans (pow_le_pow_left₀ hb.1.le hu 2)
  have yu : Y ≤ u := by nlinarith
  have disc (y : ℝ) (hmem : y ∈ Set.Icc u v) :
      |(∑ p ∈ band y v, atom R p) - (1/y - 1/v)| ≤ C / h^(N+3) := by
    have eq : (∑ p ∈ band y v, atom R p) = ∑ p ∈ band y v,
        ((rootsAt f p).card : ℝ) / p / log p := by
      apply sum_congr rfl
      intro p hp
      rw [atom, full p (mem_band.mp hp).1]
    rw [eq, band_eq]
    apply (hy y (yu.trans hmem.1) v hmem.2).trans
    rw [pow_mul]
    exact div_le_div_of_nonneg_left hc.le (by positivity)
      (pow_le_pow_left₀ hpos.le (sq.trans (pow_le_pow_left₀ up.le hmem.1 2)) _)
  apply (main_error_le R i up uv vh (by positivity) disc).trans
  rw [pow_add]
  field_simp
  linarith

end RootSieve.Signed
