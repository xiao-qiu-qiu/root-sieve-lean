import GridCapture
import JacobsthalBookCost

open Real Filter Finset
noncomputable section
namespace RootSieve.Lines
open Jacobsthal.Cartesian Jacobsthal.Denominator Signed.Window

def capacity (X : ℕ) := expFloor (2 * terminalScale X)

theorem book_size : ∀ᶠ X : ℕ in atTop,
    ((book (log (log X)) (capacity X)).card : ℝ) ≤ exp (0.001 * log X) := by
  have lg : Tendsto (fun X : ℕ => log X) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have ll := tendsto_log_atTop.comp lg
  filter_upwards [lg.eventually_gt_atTop 0, ll.eventually_ge_atTop (10 ^ 24)]
    with X xp large
  let ell := log (log X)
  let U := terminalScale X
  have top : 10 ^ 24 ≤ ell := large
  have up : 0 < U := rpow_pos_of_pos xp _
  have lp : 0 < (expFloor U : ℝ) := Nat.cast_pos.mpr (expFloor_bounds up.le).1
  have h : (capacity X : ℝ) + 1 ≤ ((expFloor U : ℝ) + 1) ^ 3 := by
    have one : 1 ≤ (expFloor U : ℝ) := Nat.one_le_cast.mpr (expFloor_bounds up.le).1
    have low := Nat.lt_floor_add_one (exp U)
    have hi : (capacity X : ℝ) ≤ exp (2 * U) := Nat.floor_le (exp_pos _).le
    rw [two_mul, exp_add] at hi
    change exp U < (expFloor U : ℝ) + 1 at low
    have sq := hi.trans (mul_self_le_mul_self (exp_pos _).le low.le)
    linarith only [sq, one_le_pow₀ one (n := 2), one_le_pow₀ one (n := 3), one]
  have book_le : (book ell (capacity X)).card ≤ (book ell (expFloor U)).card ^ 3 := by
    rw [book_card, book_card, ← pow_mul, mul_comm _ 3, pow_mul]
    exact Nat.pow_le_pow_left (by exact_mod_cast h) _
  have positive : 0 < (book ell (expFloor U)).card := by rw [book_card]; positivity
  have cost : log (book ell (expFloor U)).card ≤ exp (0.025 * ell) := book_cost xp large
  refine (Nat.cast_le.mpr book_le).trans ?_
  rw [Nat.cast_pow, ← log_le_iff_le_exp (by positivity), log_pow, Nat.cast_ofNat]
  have scale : 3000 ≤ exp (0.975 * ell) := by
    linarith only [top, add_one_le_exp (0.975 * ell)]
  have le := mul_le_mul_of_nonneg_right scale (exp_pos (0.025 * ell)).le
  rw [← exp_add, show 0.975 * ell + 0.025 * ell = ell by ring, exp_log xp] at le
  linarith only [cost, le]

end RootSieve.Lines
