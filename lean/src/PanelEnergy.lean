import FirstReturn
import TwoStep

namespace RootSieve.Signed.Panel
open Real Filter Polynomial Node

noncomputable def pay (a : ℝ) (z : Node) := max 0 (score a z) + 4 * a

theorem pay_pos {a : ℝ} (ha : 0 < a) (z : Node) : 0 ≤ pay a z :=
  add_nonneg (le_max_left _ _) (by positivity)

theorem pay_bound {f : ℤ[X]} (hf : NoFixedPrime f)
    (q1 : BandQ1 (fun p => (rootsAt f p).card)) {a K D : ℝ} (ha : 0 < a) (hk : 0 < K)
    (asym : ∀ t : ℝ, 1 ≤ t → |sqSum (ratio f) (exp t) - a * t| ≤ D)
    (pos : ∀ᶠ X : ℕ in atTop, ∀ R : Table, Full f R → 1 ≤ energy a K R X) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ R : Table, Full f R →
      total X (0.24 * log X) (root X R) (pay a) ≤ C * energy a K R X := by
  obtain ⟨J, hj, _, scores, _⟩ := energy_rows hf q1 ha asym
  obtain ⟨F, hF, lower⟩ := boundary hf q1 ha asym
  obtain ⟨B, hb, approx⟩ := balance_row hf q1
  let M := F + 4 * a
  have hm : 0 < M := by unfold M; positivity
  let L := J + 1 + M * B
  obtain ⟨C, hc, telescope⟩ := return_telescope hf q1 (show 0 ≤ L by unfold L; positivity)
  obtain ⟨T, hT⟩ := eventually_atTop.mp ((eventually_ge_atTop (16 : ℝ)).and
    (telescope.and (scores.and (lower.and approx))))
  have grow : Tendsto (fun X : ℕ => log X) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine ⟨1 + M + C, by positivity, ?_⟩
  filter_upwards [pos, grow.eventually_ge_atTop (5 * T), grow.eventually_gt_atTop 0,
    grow.eventually (tendsto_log_atTop.eventually_ge_atTop 1)]
    with X positive ht xp hl R full
  let b := 0.24 * log X
  have tb : T ≤ b := by unfold b; linarith only [ht, xp]
  have b16 := (hT b tb).1
  have cut : bottom (log X) ≤ b := by
    unfold bottom b
    rw [div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left hl xp.le, xp]
  have fits : b ≤ log X / 3 := by unfold b; linarith only [xp]
  have high (z : Node) (vz : Valid f X b z) := hT z.h (tb.trans (vz.bv.trans vz.vh))
  have est := (hT b tb).2.1 X R full cut fits (pay a) (fun z => score a z + M * harmonic z)
  have bound : total X b (root X R) (pay a) ≤ score a (root X R) + M * harmonic (root X R) +
      C * (b / log X) ^ (1.04 : ℝ) := by
    apply est
    · intro z vz stop
      have e := (high z vz).2.2.2.1 z.R z.m z.i z.v vz.full vz.frame
        ((vz.above b16 cut).trans vz.bv) vz.vh
      have ratele : exp (-1.01 * max (z.h / z.v) 3) ≤ 1 :=
        exp_le_one_iff.mpr (by linarith [le_max_right (z.h / z.v) (3 : ℝ)])
      have low : -F ≤ score a z :=
        (neg_le_neg (mul_le_of_le_one_right hF.le ratele)).trans e
      have nn : 0 ≤ tail b z := Real.rpow_nonneg (div_nonneg vz.bpos.le vz.hpos.le) _
      rw [harmonic_stop vz stop, mul_one, pay]
      unfold M
      rw [← max_add_add_right]
      exact max_le (by linarith only [nn, low]) (by linarith only [nn, hF])
    · intro z vz live
      have s : row b z (score a) ≤ score a z + (J + 1) * exp (-1.01 * (z.h / b)) :=
        (high z vz).2.2.1 _ _ _ _ _ vz.full vz.frame (vz.above b16 cut) vz.bv (vz.twice live)
      have harm : |harmonic z - row b z harmonic| ≤ B * exp (-1.01 * (z.h / b)) := by
        rw [row_harmonic]
        exact (high z vz).2.2.2.2 z.R z.i b z.v vz.full (vz.above b16 cut) vz.bv (vz.margin live)
      rw [row_add, row_scale]
      unfold L
      linarith only [s, mul_le_mul_of_nonneg_left (abs_le.mp harm).1 hm.le]
  rw [harmonic_root R xp, mul_one] at bound
  have price : (b / log X) ^ (1.04 : ℝ) ≤ 1 :=
    Real.rpow_le_one (div_nonneg (by linarith only [b16]) xp.le)
      ((div_le_one xp).mpr (by linarith only [fits, xp])) (by norm_num)
  have eq : energy a K R X = K + 1 + score a (root X R) := rfl
  change total X b (root X R) (pay a) ≤ _
  linarith only [bound, eq, hk, mul_le_mul_of_nonneg_left price hc.le,
    mul_le_mul_of_nonneg_left (positive R full) (add_pos hm hc).le]

end RootSieve.Signed.Panel
