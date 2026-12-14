import GridCandidates
import GridLayers

open Finset Real Filter
open scoped Classical
noncomputable section
namespace RootSieve.Grid
open Jacobsthal.Grid Jacobsthal.Cartesian Jacobsthal.Denominator

theorem small_height : ∀ᶠ X : ℕ in atTop,
    (log X) ^ (0.01 : ℝ) ≤ 0.001 * log X := by
  have lg : Tendsto (fun X : ℕ => log X) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have tiny := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 0.99)).comp lg
  filter_upwards [lg.eventually_gt_atTop 0, tiny.eventually_le_const
    (by norm_num : (0 : ℝ) < 0.001)] with X xp le
  change (log X) ^ (-(0.99 : ℝ)) ≤ 0.001 at le
  rwa [show -(0.99 : ℝ) = 0.01 - 1 by norm_num, rpow_sub_one xp.ne', div_le_iff₀ xp] at le

private theorem bins {X : ℕ} (big : 1000 ≤ log X) :
    0 < span X ∧ ((X / span X + 1 : ℕ) : ℝ) ≤ 2 * exp (0.84 * log X) := by
  have xp : 0 < log X := by linarith only [big]
  obtain ⟨pos, low, _, _⟩ := expFloor_bounds (show 0 ≤ 0.2 * log X by positivity)
  have sp : 0 < (span X : ℝ) := Nat.cast_pos.mpr pos
  have rp := zero_lt_one.trans ((log_pos_iff (Nat.cast_nonneg X)).mp xp)
  have le : (X : ℝ) / span X ≤ exp (0.84 * log X) := by
    rw [← log_le_iff_le_exp (div_pos rp sp), log_div rp.ne' sp.ne']
    unfold span
    linarith only [big, low]
  have n : ((X / span X : ℕ) : ℝ) ≤ (X : ℝ) / span X := by
    rw [le_div_iff₀ sp]
    exact_mod_cast Nat.div_mul_le_self X (span X)
  refine ⟨pos, ?_⟩
  push_cast
  linarith only [le, n, one_le_exp_iff.mpr (by positivity : 0 ≤ 0.84 * log X)]

theorem grid_budget : ∀ᶠ X : ℕ in atTop,
    ∀ (curves : Finset (Curve (limitAt X))) (points : Finset Point),
    (curves.card : ℝ) ≤ exp (0.001 * log X) →
    (∀ x : ℕ, ((points.filter fun p => p.1 = x).card : ℝ) ≤ exp (0.001 * log X)) →
    (∀ p ∈ points, p.1 ≤ X ∧ p.2 ≤ X) →
    (∀ p ∈ points, ∃ curve ∈ curves, curve.through p.1 p.2) →
    ∃ (pool : Finset ℚ) (bad : Finset Point), (pool.card : ℝ) ≤ exp (log X / 100) ∧
      (∀ a ∈ pool, small X (span X) a) ∧ (bad.card : ℝ) ≤ 102 * exp (0.85 * log X) ∧
      ∀ p ∈ points, p ∈ bad ∨ ∃ a ∈ pool, matchesPoint (span X) a p := by
  have lg : Tendsto (fun X : ℕ => log X) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [grid_scale, small_height, lg.eventually_ge_atTop 1000]
    with X scale tiny big curves points few width fits hits
  obtain ⟨pos, cover, high, steps, rows, sizes, _⟩ := scale
  let cap := expFloor (0.001 * log X)
  have layers_le : (cap : ℝ) ≤ exp (0.001 * log X) := Nat.floor_le (exp_pos _).le
  have combined : ((cap * curves.card : ℕ) : ℝ) ≤ exp (0.002 * log X) := by
    rw [Nat.cast_mul, show 0.002 * log X = 0.001 * log X + 0.001 * log X by ring, exp_add]
    exact mul_le_mul layers_le few (Nat.cast_nonneg _) (exp_pos _).le
  have order : (limitAt X : ℝ) ≤ exp (0.001 * log X) :=
    (Nat.floor_le (exp_pos (log X ^ (0.01 : ℝ))).le).trans (exp_le_exp.mpr tiny)
  have size : ((cap * curves.card * (2 * limitAt X) : ℕ) : ℝ) ≤ exp (log X / 100) := by
    have two : 2 ≤ exp (0.007 * log X) := by linarith only [big, add_one_le_exp (0.007 * log X)]
    rw [Nat.cast_mul, Nat.cast_mul 2, Nat.cast_ofNat]
    refine (mul_le_mul combined (mul_le_mul two order (Nat.cast_nonneg _) (exp_pos _).le)
      (by positivity) (exp_pos _).le).trans_eq ?_
    rw [← exp_add, ← exp_add]
    congr 1
    ring
  have loss := error_budget high steps rows sizes
    (combined.trans (exp_le_exp.mpr (by linarith only [big] : 0.002 * log X ≤ 0.01 * log X)))
  have layer : ∀ x : ℕ, (points.filter fun p => p.1 = x).card ≤ cap :=
    fun x => (Nat.le_floor_iff (exp_pos _).le).mpr (width x)
  have graphs := layered_cover pos curves points layer (fun p hp =>
    ⟨(fits p hp).1.trans_lt cover, (fits p hp).2.trans_lt cover⟩) hits
  obtain ⟨sp, pay⟩ := bins big
  obtain ⟨pool, bad, short, bounded, exceptions, hit⟩ := centres sp fits graphs
  refine ⟨pool, bad, (Nat.cast_le.mpr short).trans size, bounded,
    (Nat.cast_le.mpr exceptions).trans ?_, hit⟩
  rw [Nat.cast_add, Nat.cast_mul (cap * curves.card * (2 * limitAt X))]
  refine (add_le_add loss (mul_le_mul size pay (Nat.cast_nonneg _) (exp_pos _).le)).trans ?_
  have exp_le := exp_le_exp.mpr (by linarith only [big] : 0.75 * log X ≤ 0.85 * log X)
  rw [mul_left_comm (exp _) 2, ← exp_add,
    show log X / 100 + 0.84 * log X = 0.85 * log X by ring]
  linarith only [exp_le]

end RootSieve.Grid
