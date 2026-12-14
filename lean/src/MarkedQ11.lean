import MarkedChoice
import BandMass
import EulerBound

namespace RootSieve.Marked
open Finset Real Filter Polynomial
noncomputable section

/-- Marks on the logarithmic interval (y,z]. -/
def marks (y z : ℝ) := (Ioc ⌊exp y⌋₊ ⌊exp z⌋₊).filter Nat.Prime

theorem mem_marks {y z : ℝ} {p : ℕ} :
    p ∈ marks y z ↔ Nat.Prime p ∧ y < log p ∧ log p ≤ z := by
  rw [marks, mem_filter, and_comm]
  apply and_congr_right
  intro prime
  have pp : 0 < (p : ℝ) := by exact_mod_cast prime.pos
  rw [mem_Ioc, Nat.floor_lt (exp_pos _).le, Nat.le_floor_iff (exp_pos _).le,
    lt_log_iff_exp_lt pp, log_le_iff_le_exp pp]

variable {f : ℤ[X]} {a D : ℝ}

theorem mark_estimates (hf : NoFixedPrime f) (q1 : BandQ1 (fun p => (rootsAt f p).card)) :
    ∀ᶠ y : ℝ in atTop, ∀ z : ℝ, y ≤ z →
      log z - log y - 1 ≤ load (ratio f) (marks y z) ∧
      ∀ p ∈ marks y z, ratio f p ≤ 1/10000 := by
  obtain ⟨C, _, est⟩ := band_mass_Ioc _ q1 1
  let B := (f.natDegree : ℝ) * (f.natDegree + 1 : ℝ)
  filter_upwards [est, eventually_ge_atTop C, eventually_gt_atTop (0 : ℝ),
    tendsto_exp_atTop.eventually_ge_atTop (10000 * B)] with y hy yc yp yb z yz
  constructor
  · have h := (abs_le.mp (hy z yz)).1
    rw [pow_one] at h
    unfold load marks
    refine le_trans ?_ (sum_le_sum (s := (Ioc ⌊exp y⌋₊ ⌊exp z⌋₊).filter Nat.Prime)
      (f := fun p => ((rootsAt f p).card : ℝ) / p) (g := ratio f) ?_)
    · linarith only [h, (div_le_one yp).mpr yc]
    · intro p hp
      have hlow := (ratio_bounds hf (mem_filter.mp hp).2).1
      have hlog := log_le_sub_one_of_pos (add_pos_of_pos_of_nonneg one_pos (ratio_nonneg hf p))
      linarith only [hlow, hlog]
  · intro p hp
    obtain ⟨prime, low, _⟩ := mem_marks.mp hp
    have pp : 0 < (p : ℝ) := by exact_mod_cast prime.pos
    refine (ratio_bounds hf prime).2.trans ?_
    change B / p ≤ 1/10000
    rw [div_le_iff₀ pp]
    linarith only [yb, (lt_log_iff_exp_lt pp).mp low]

/-- Q11 with logarithms of the two denominator endpoints l,u and of the mark endpoints y,z.
The weight multiplier is a, the coefficient in the squarefree sum asymptotic. -/
theorem q11 (hf : NoFixedPrime f) (q1 : BandQ1 (fun p => (rootsAt f p).card))
    (ha : 0 < a) (asym : ∀ t : ℝ, 1 ≤ t → |sqSum (ratio f) (exp t) - a*t| ≤ D) :
    ∀ᶠ y : ℝ in atTop, ∀ (z l u base gain : ℝ) (h : ℕ),
      y ≤ z → 1 + 2*z ≤ l → l ≤ u → 10000*D ≤ a*(u-l) →
      u = base + gain/2 → u-l ≤ gain →
      1001 ≤ log z - log y → 2*(h : ℝ) + 1 ≤ log z - log y →
      let P := marks y z
      let W := ratio f
      let H := ∑ n ∈ chosen W P l u h, g W n
      (∑ n ∈ bad P l u h, g W n) ≤ a*(u-l)/20 ∧
      a * (base + 0.4*gain) ≤ H ∧ H ≤ a * (base + gain) := by
  filter_upwards [mark_estimates hf q1, eventually_ge_atTop (0 : ℝ)]
    with y estimate yp z l u base gain h yz fit order wide upper width many gap
  obtain ⟨lower, small⟩ := estimate z yz
  have setup : Setup (ratio f) (marks y z) a D l u (1/10000) :=
    ⟨ratio_nonneg hf, asym, by linarith, order, fun _ hp => (mem_marks.mp hp).1,
      fun p hp => by linarith only [fit, (mem_marks.mp hp).2.2], small⟩
  have plenty : 1000 ≤ load (ratio f) (marks y z) := by linarith
  have enough : (h : ℝ) ≤ load (ratio f) (marks y z) / 2 := by linarith
  exact ⟨setup.discard_small ha wide plenty enough, setup.choose ha wide plenty enough upper width⟩

end
end RootSieve.Marked
