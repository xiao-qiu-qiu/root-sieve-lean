import ReturnTelescope
import ReturnBalance
import ReturnEnergy

noncomputable section
namespace RootSieve.Signed.Node
open Real Filter Finset Polynomial

def harmonic (n : Node) := balance n.i (n.h / n.v)

def score (a : ℝ) (n : Node) := defect profile a n.i n.R n.m n.h n.v

def after (a K : ℝ) (n : Node) := energy a K n.R (⌈exp n.h⌉₊ - 1)

theorem harmonic_root {X : ℕ} (R : Table) (xp : 0 < log X) :
    harmonic (root X R) = 1 := by
  apply balance_unit
  change log X / (log X / 3) ≤ 3
  field_simp
  exact le_rfl

theorem harmonic_stop {f : ℤ[X]} {X : ℕ} {b : ℝ} {z : Node} (valid : Valid f X b z)
    (stop : z.stopped) : harmonic z = 1 := by
  rw [harmonic, stop.2.1]
  exact balance_unit ((div_le_iff₀ valid.vpos).mpr stop.2.2)

theorem row_harmonic (z : Node) (b : ℝ) : row b z harmonic =
    ∑ p ∈ band b z.v, (z.R p).card *
      (weight z.h p * balance (!z.i) ((z.h - log p) / log p)) := by
  simp only [row, harmonic, next, sum_const, nsmul_eq_mul]

structure Estimates (a K C Xb : ℝ) (X : ℕ) (R : Table) : Prop where
  norm : |total X Xb (root X R) (fun _ => 1) - 1| ≤ C * (Xb / log X) ^ (1.04 : ℝ)
  mean : total X Xb (root X R) (after a K) ≤ energy a K R X + C * (Xb / log X) ^ (1.04 : ℝ)
  moment : total X Xb (root X R) (tail Xb) ≤ C * (Xb / log X) ^ (1.04 : ℝ)

theorem first_return {f : ℤ[X]} (hf : NoFixedPrime f)
    (q1 : BandQ1 (fun p => (rootsAt f p).card)) {a D : ℝ} (ha : 0 < a)
    (asym : ∀ t : ℝ, 1 ≤ t → |sqSum (ratio f) (exp t) - a * t| ≤ D) :
    ∃ K C : ℝ, 0 < K ∧ 0 < C ∧
      (∀ᶠ X : ℕ in atTop, ∀ R : Table, Full f R → 1 ≤ energy a K R X) ∧
      ∀ᶠ X : ℕ in atTop, ∀ (R : Table) (b : ℝ), Full f R → bottom (log X) ≤ b →
        b ≤ log X / 3 → Estimates a K C b X R := by
  obtain ⟨K, hk, pos, scores, terminal⟩ := energy_rows hf q1 ha asym
  obtain ⟨B, hb, approx⟩ := balance_row hf q1
  let L := (K+1) * (B+1)
  have hl : B ≤ L := by unfold L; nlinarith
  obtain ⟨C, hc, telescope⟩ := return_telescope hf q1 (hb.le.trans hl)
  obtain ⟨T, hT⟩ := eventually_atTop.mp ((eventually_ge_atTop (16 : ℝ)).and
    (telescope.and (scores.and (terminal.and approx))))
  have large := bottom_grows.comp
    (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  refine ⟨K, C, hk, hc, pos, ?_⟩
  filter_upwards [large.eventually_ge_atTop T] with X hx R b full cut fits
  have tb := hx.trans cut
  have b16 := (hT b tb).1
  have b1 : 1 ≤ b := by linarith
  have xp : 0 < log X := by linarith
  have apply_tree := (hT b tb).2.1 X R full cut fits
  have high (z : Node) (vz : Valid f X b z) := hT z.h (tb.trans (vz.bv.trans vz.vh))
  have harm (z : Node) (vz : Valid f X b z) (live : ¬z.stopped) :
      |harmonic z - row b z harmonic| ≤ B * exp (-1.01 * (z.h/b)) := by
    rw [row_harmonic]
    exact (high z vz).2.2.2.2 z.R z.i b z.v vz.full (vz.above b16 cut) vz.bv (vz.margin live)
  have paid (z : Node) : B * exp (-1.01 * (z.h/b)) ≤ L * exp (-1.01 * (z.h/b)) :=
    mul_le_mul_of_nonneg_right hl (exp_pos _).le
  have zero (z : Node) (vz : Valid f X b z) : 0 ≤ tail b z :=
    Real.rpow_nonneg (div_nonneg vz.bpos.le vz.hpos.le) _
  constructor
  · have upper := apply_tree (fun _ => 1) harmonic (by
      intro z vz stop
      rw [harmonic_stop vz stop]
      exact le_add_of_nonneg_right (zero z vz)) (by
      intro z vz live
      linarith only [(abs_le.mp ((harm z vz live).trans (paid z))).1])
    have lower := apply_tree (fun _ => -(1 : ℝ)) (fun z => -harmonic z) (by
      intro z vz stop
      rw [harmonic_stop vz stop]
      exact le_add_of_nonneg_right (zero z vz)) (by
      intro z vz live
      rw [show row b z (fun y => -harmonic y) = -row b z harmonic by simp [row]]
      linarith only [(abs_le.mp ((harm z vz live).trans (paid z))).2])
    rw [harmonic_root R xp] at upper
    rw [harmonic_root R xp, total_neg X b _ (fun _ => 1)] at lower
    exact abs_le.mpr ⟨by linarith only [lower], by linarith only [upper]⟩
  · have bound := apply_tree (after a K) (fun z => score a z + (K+1) * harmonic z) (by
      intro z vz stop
      rw [harmonic_stop vz stop, mul_one, score, stop.2.1, add_comm _ (K+1)]
      exact (high z vz).2.2.2.1 _ _ _ _ vz.frame b1 vz.bv vz.vh stop.2.2) (by
      intro z vz live
      have s : row b z (score a) ≤ score a z + (K+1)*exp (-1.01*(z.h/b)) :=
        (high z vz).2.2.1 _ _ _ _ _ vz.full vz.frame (vz.above b16 cut) vz.bv (vz.twice live)
      rw [row_add, row_scale]
      unfold L
      linarith only [s, mul_le_mul_of_nonneg_left (abs_le.mp (harm z vz live)).1
        (by positivity : 0 ≤ K+1)])
    rw [harmonic_root R xp, mul_one, add_comm _ (K+1)] at bound
    exact bound
  · have bound := apply_tree (tail b) (fun _ => 0) (by intros; simp) (by
      intro z _ _
      have lp := hb.trans_le hl
      simp only [row, mul_zero, sum_const_zero, zero_add]
      positivity)
    rwa [zero_add] at bound

end RootSieve.Signed.Node
