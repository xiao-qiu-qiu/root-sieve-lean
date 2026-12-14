import TransferError
import ReturnRowKernel

namespace RootSieve.Signed.ReturnRow
open Real Filter Finset Polynomial Jacobsthal.Signed.Node
noncomputable section

def loc (h : ℝ) (p : ℕ) := (h - log p) / log p

def mass (R : Table) (p : ℕ) : ℝ := (R p).card / (p : ℝ)

theorem mass_nonneg (R : Table) (p : ℕ) : 0 ≤ mass R p := by unfold mass; positivity

def mass_estimate (R : Table) (h E : ℝ) :=
  ∀ u v : ℝ, bottom h ≤ u → u ≤ v →
    (∑ p ∈ band u v, mass R p) ≤ log v - log u + E

theorem estimates {f : ℤ[X]} (hf : NoFixedPrime f)
    (q1 : BandQ1 (fun p => (rootsAt f p).card)) :
    ∀ᶠ h : ℝ in atTop, 18 ≤ h ∧ 1 ≤ bottom h ∧
      ∃ E : ℝ, 0 ≤ E ∧ E * (16 * h) ≤ 0.0005 ∧ E ≤ 1 ∧
        ∀ R : Table, Full f R → mass_estimate R h E := by
  obtain ⟨C, hc, hC⟩ := band_mass _ f.natDegree (fun _ hp => (local_bounds hf hp).1) q1 4
  obtain ⟨Y, hy⟩ := eventually_atTop.mp hC
  filter_upwards [bottom_square, eventually_ge_atTop (18 : ℝ), eventually_ge_atTop (Y^2),
    eventually_ge_atTop (32000*C)] with h hb hh hY hbig
  have hp : 0 < h := by linarith
  refine ⟨hh, by nlinarith [hb.1, hb.2], C / h^2, by positivity, ?_, ?_, ?_⟩
  · field_simp
    linarith
  · rw [div_le_one (by positivity)]
    nlinarith
  intro R full u v hu uv
  have up := hb.1.trans_le hu
  have sq := hb.2.trans (pow_le_pow_left₀ hb.1.le hu 2)
  have yu : Y ≤ u := by nlinarith
  have eq : (∑ p ∈ band u v, mass R p) =
      ∑ p ∈ band u v, ((rootsAt f p).card : ℝ) / p := by
    apply sum_congr rfl
    intro p hmem
    rw [mass, full p (mem_band.mp hmem).1]
  rw [eq, band_eq, ← sub_le_iff_le_add']
  exact (abs_le.mp (hy u yu v uv)).2.trans (div_le_div_of_nonneg_left hc.le
    (by positivity) ((pow_le_pow_left₀ hp.le sq 2).trans_eq (by ring)))

theorem reweight (R : Table) {b h : ℝ} {p : ℕ} (bp : 0 < b)
    (lp : 0 < log p) (gap : 0 < h - log p) :
    (R p).card * (weight h p * (b / (h - log p)) ^ (1.04 : ℝ)) =
      (b / h) ^ (1.04 : ℝ) * (mass R p * (1 + 1 / loc h p) ^ (3.04 : ℝ)) := by
  have hp : 0 < h := by linarith
  have ratio := div_pos hp gap
  have eq : 1 + 1 / loc h p = h / (h - log p) := by
    rw [loc, one_div, inv_div]
    field_simp
    ring
  have tail : (b / (h - log p)) ^ (1.04 : ℝ) =
      (b / h) ^ (1.04 : ℝ) * (h / (h - log p)) ^ (1.04 : ℝ) := by
    rw [← Real.mul_rpow (div_pos bp hp).le ratio.le, div_mul_div_cancel₀ hp.ne']
  rw [eq, tail, weight, mass, show (3.04 : ℝ) = (2 : ℕ) + 1.04 by norm_num,
    rpow_add ratio, rpow_natCast]
  ring

theorem live_reweight (R : Table) (i : Bool) {b h : ℝ} {p : ℕ} (bp : 0 < b)
    (lp : 0 < log p) (gap : 0 < h - log p) :
    (R p).card * (weight h p * budget (!i) b (h - log p) (log p)) =
      (b / h) ^ (1.04 : ℝ) * (mass R p * liveFactor i (loc h p)) := by
  have flip : envelope (!i) (loc h p) =
      if i then Jacobsthal.Tilt.Hneg (loc h p) else Jacobsthal.Tilt.Hplus (loc h p) := by
    cases i <;> rfl
  rw [budget, ← mul_assoc (weight h p), ← mul_assoc, reweight R bp lp gap, liveFactor, ← flip]
  unfold loc
  ring

end
end RootSieve.Signed.ReturnRow
