import ReturnFlow
import ReturnReserve

open scoped Classical
noncomputable section
namespace RootSieve.Signed.Node
open Real Finset Polynomial Filter

def tail (b : ℝ) (n : Node) := (b / n.h) ^ (1.04 : ℝ)

def reserve (b C : ℝ) (n : Node) :=
  if ¬n.stopped then C * budget n.i b n.h n.v else tail b n

variable {f : ℤ[X]} {X : ℕ} {b : ℝ} {n : Node}

theorem Valid.above (valid : Valid f X b n) (big : 16 ≤ b) (cut : bottom (log X) ≤ b) :
    bottom n.h ≤ b :=
  (bottom_mono (big.trans (valid.bv.trans valid.vh)) valid.height_le).trans cut

theorem Valid.twice (valid : Valid f X b n) (live : ¬n.stopped) : 2 * n.v ≤ n.h := by
  have h := valid.margin live
  split at h <;> linarith [valid.vpos]

theorem reserve_eq (valid : Valid f X b n) (C : ℝ) :
    row b n (reserve b C) = ∑ p ∈ band b n.v, (n.R p).card * (weight n.h p *
      (if n.i = true ∨ 3 < (n.h - log p) / log p
       then C * budget (!n.i) b (n.h - log p) (log p)
       else 1 * (b / (n.h - log p)) ^ (1.04 : ℝ))) := by
  refine sum_congr rfl fun p hp => ?_
  rw [← nsmul_eq_mul, ← sum_const]
  apply sum_congr rfl
  intro x _
  simp only [reserve, valid.live_iff hp x]
  simp only [tail, next, one_mul]

/-- The same allowance handles terminal rounding and errors at all live nodes. -/
theorem return_telescope (hf : NoFixedPrime f) (q1 : BandQ1 (fun p => (rootsAt f p).card))
    {L : ℝ} (hl : 0 ≤ L) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ b : ℝ in atTop, ∀ (X : ℕ) (R : Table), Full f R →
      bottom (log X) ≤ b → b ≤ log X / 3 → ∀ (pay base : Node → ℝ),
      (∀ z : Node, Valid f X b z → z.stopped → pay z ≤ base z + tail b z) →
      (∀ z : Node, Valid f X b z → ¬z.stopped →
        row b z base ≤ base z + L * exp (-1.01 * (z.h / b))) →
      total X b (root X R) pay ≤ base (root X R) + C * (b / log X) ^ (1.04 : ℝ) := by
  obtain ⟨C, hc, rows⟩ := reserve_row hf q1 L 1 hl zero_le_one
  obtain ⟨H, hH⟩ := eventually_atTop.mp rows
  refine ⟨C, hc, ?_⟩
  filter_upwards [eventually_ge_atTop H, eventually_ge_atTop (16 : ℝ)]
    with b big b16 X R full cut fits pay base terminal step
  have bp : 0 < b := by linarith
  have xp : 0 < log X := by linarith
  have start := valid_root full bp fits
  let potential (z : Node) := base z + reserve b C z
  have bound : total X b (root X R) pay ≤ mass X (root X R) * potential (root X R) := by
    apply total_bound start
    · intro z vz stop
      simpa only [potential, reserve, ite_eq_right (not_not.mpr stop)] using terminal z vz stop
    · intro z vz live
      have raw := hH z.h (big.trans (vz.bv.trans vz.vh)) z.R z.i b z.v vz.full
        (vz.above b16 cut) vz.bv (vz.margin live)
      rw [← reserve_eq vz C] at raw
      unfold potential
      rw [row_add, show reserve b C z = _ from ite_eq_left live]
      linarith only [step z vz live, raw]
  rw [mass_root R xp, one_mul] at bound
  apply bound.trans
  apply add_le_add_right
  have first : ¬(root X R).stopped := fun h => h.1 rfl
  rw [reserve, ite_eq_left first, budget, root]
  simp only [envelope, ite_true, Jacobsthal.Tilt.Hplus]
  exact mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_right (by positivity) (exp_le_one_iff.mpr (by
      exact neg_nonpos.mpr (by positivity)))) hc.le

end RootSieve.Signed.Node
