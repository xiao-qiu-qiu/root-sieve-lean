import SharpFrame
import RealFrame
import TransferError

namespace RootSieve.Signed
open Real Finset Filter Polynomial AnalyticNumberTheory.SieveMethods

theorem near_bound {f : ℤ[X]} (hf : NoFixedPrime f) {a D : ℝ} (ha : 0 < a)
    (asym : ∀ t : ℝ, 1 ≤ t → |sqSum (ratio f) (exp t) - a * t| ≤ D) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ h : ℝ in atTop, ∀ (R : Table) (m : ℕ) (i : Bool) (v : ℝ),
      Full f R → RealFrame m h → 0 < v → v ≤ h → h ≤ 2 * v →
      -K ≤ defect profile a i R m h v := by
  obtain ⟨K, hK, upper⟩ := sharp_frame hf ha asym
  refine ⟨K, hK, ?_⟩
  filter_upwards [upper] with h hu R m i v full frame hv vh h2
  have low := (one_le_div hv).mpr vh
  have high := (div_le_iff₀ hv).mpr h2
  have init := linearSieve_initial
    (show max 1 (h / v) ∈ Set.Icc (1 : ℝ) 2 from
      ⟨le_max_left .., max_le (by norm_num) high⟩)
  cases i
  · have hzero : linearSieveProfile false (h / v) = 0 := init.2
    have hcount : 0 ≤ a * cost h * count R m v := by unfold cost; positivity
    simp only [defect, sign, model, profile, hzero, mul_zero, Bool.false_eq_true, ite_false]
    linarith only [hcount, hK]
  · have hflat : profile true (h / v) = 2 := by
      change h / v * (exp (-eulerMascheroniConstant) * linearSieveUpper (max 1 (h / v))) = 2
      rw [init.1, max_eq_right low, ← mul_div_assoc, exp_neg]
      have pos := hv.trans_le vh
      field_simp
    simp only [defect, sign, model, hflat, ite_true, one_mul]
    linarith only [hu m R v frame.error low high hv full]

theorem near_row {f : ℤ[X]} (hf : NoFixedPrime f)
    (q1 : BandQ1 (fun p => (rootsAt f p).card)) :
    ∀ᶠ h : ℝ in atTop, ∀ (R : Table) (v : ℝ), Full f R → bottom h ≤ v → 2 * v ≤ h →
      (∑ p ∈ (band (bottom h) v).filter (fun p : ℕ => ¬ 2 ≤ (h - log p) / log p),
        (R p).card * weight h p) ≤ 20 * exp (1.01 * 3) * exp (-1.01 * max (h / v) 3) := by
  obtain ⟨C, hc, mass⟩ := band_mass _ f.natDegree (fun _ hp => (local_bounds hf hp).1) q1 1
  obtain ⟨Y, hY⟩ := eventually_atTop.mp mass
  filter_upwards [bottom_square, eventually_ge_atTop (3 * C), eventually_ge_atTop (3 * Y)]
    with h hb hC hy R v full hv vh
  have vp := hb.1.trans_le hv
  have hp : 0 < h := by linarith only [vp, vh]
  let P := (band (bottom h) v).filter (fun p : ℕ => ¬ 2 ≤ (h - log p) / log p)
  have bounds {p : ℕ} (hmem : p ∈ P) : p.Prime ∧ h / 3 < log p ∧ log p < v := by
    obtain ⟨hband, hnear⟩ := mem_filter.mp hmem
    obtain ⟨prime, lo, hi⟩ := mem_band.mp hband
    have short := (div_lt_iff₀ (hb.1.trans_le lo)).mp (lt_of_not_ge hnear)
    exact ⟨prime, by linarith only [short], hi⟩
  change (∑ p ∈ P, (R p).card * weight h p) ≤ _
  by_cases hne : P.Nonempty
  swap
  · rw [show P = ∅ from not_nonempty_iff_eq_empty.mp hne, sum_empty]
    positivity
  obtain ⟨p, hmem⟩ := hne
  have vbig := (bounds hmem).2.1.trans (bounds hmem).2.2
  rw [max_eq_right ((div_le_iff₀ vp).mpr (by linarith only [vbig])),
    neg_mul, mul_assoc, ← exp_add, add_neg_cancel, exp_zero, mul_one]
  have sub : P ⊆ band (h / 3) (h / 2) := by
    intro q hq
    obtain ⟨prime, lo, hi⟩ := bounds hq
    exact mem_band.mpr ⟨prime, lo.le, by linarith only [hi, vh]⟩
  have estimate := hY (h / 3) (by linarith only [hy]) (h / 2) (by linarith only [hp])
  rw [← band_eq, pow_one, ← log_div (by positivity) (by positivity),
    show h / 2 / (h / 3) = 3 / 2 by field_simp] at estimate
  have err : C / (h / 3) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith only [hC])
  calc
    _ ≤ ∑ q ∈ P, 4 * ((rootsAt f q).card / (q : ℝ)) := by
      refine sum_le_sum fun q hq => ?_
      obtain ⟨prime, _, hi⟩ := bounds hq
      have hd : 0 < h - log q := by linarith only [hi, vh, vp]
      have ratio : h / (h - log q) ≤ 2 := (div_le_iff₀ hd).mpr (by linarith only [hi, vh])
      have sq : (h / (h - log q)) ^ 2 ≤ 4 := by
        exact (pow_le_pow_left₀ (by positivity) ratio 2).trans_eq (by norm_num)
      rw [weight, full q prime, ← mul_div_assoc, ← mul_div_assoc, mul_comm (4 : ℝ)]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left sq (Nat.cast_nonneg _))
        (Nat.cast_nonneg _)
    _ ≤ ∑ q ∈ band (h / 3) (h / 2), 4 * ((rootsAt f q).card / (q : ℝ)) :=
      sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity)
    _ ≤ 20 := by
      rw [← mul_sum]
      linarith only [(abs_le.mp estimate).2, err, log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]

end RootSieve.Signed
