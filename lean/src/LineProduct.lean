import JacobsthalLocus

open Real Finset
namespace RootSieve.Lines
open Jacobsthal.Interpolation
open Jacobsthal.Signed.Boundary (block mem_block)

/-- Size comparison on a labelled subset of a dyadic prime interval. The interpolation
parameter M includes the cost of allowing several intercepts at a single prime. -/
theorem force {M Q X order height count : ℕ} {P hits : Finset ℕ} {F : ℝ}
    (large : 100 ≤ F) (top : 1 ≤ log X) (fast : 100 * log X ≤ F)
    (above : 1 ≤ log Q) (upper : log (2 * (Q : ℝ)) ≤ log X)
    (room : F ^ 4 ≤ M) (degree : order = orderAt M F)
    (many : 100 * (M : ℝ) ≤ F * P.card)
    (few : (count : ℝ) ≤ 2 * (M : ℝ) * P.card / F ^ 100)
    (cost : height ^ ((order + 1) ^ 2) ≤ (2 * Q) ^ (count * (2 * order + 1)))
    (inside : hits ⊆ block Q) (common : (P.card : ℝ) / F ^ 2 ≤ hits.card) :
    (order + 1) ^ 2 * (height * X ^ (2 * order)) < ∏ q ∈ hits, q := by
  have fp : 0 < F := by linarith only [large]
  have mp : 0 < (M : ℝ) := lt_of_lt_of_le (by positivity) room
  have qp := zero_lt_one.trans ((log_pos_iff (Nat.cast_nonneg Q)).mp (by linarith only [above]))
  have xp := zero_lt_one.trans ((log_pos_iff (Nat.cast_nonneg X)).mp (by linarith only [top]))
  have mass : 0 < (P.card : ℝ) :=
    pos_of_mul_pos_right ((mul_pos (by norm_num) mp).trans_le many) fp.le
  have valid (q : ℕ) (hq : q ∈ hits) := (mem_block.mp (inside hq)).2.2
  have pp : 0 < ∏ q ∈ hits, q := prod_pos fun q hq => (valid q hq).pos
  by_cases zero : height = 0
  · simpa only [zero, zero_mul, mul_zero] using pp
  have hp := Nat.pos_of_ne_zero zero
  have lower : (P.card : ℝ) / F ^ 2 ≤ log (∏ q ∈ hits, q : ℕ) := by
    rw [Nat.cast_prod, log_prod (fun q hq => (Nat.cast_pos.mpr (valid q hq).pos).ne')]
    refine common.trans ?_
    calc
      _ = ∑ _q ∈ hits, (1 : ℝ) := by simp
      _ ≤ _ := sum_le_sum fun _ hq => above.trans
        (log_le_log qp (Nat.cast_le.mpr (mem_block.mp (inside hq)).1.le))
  have low : (M : ℝ) ≤ ((order : ℝ) + 1) * F ^ 4 := by
    rw [degree]
    exact (div_le_iff₀ (by positivity : 0 < F ^ 4)).mp (Nat.lt_floor_add_one _).le
  have high : ((order : ℝ) + 1) * F ^ 4 ≤ 2 * M := by
    rw [degree, orderAt]
    have h := (le_div_iff₀ (by positivity : 0 < F ^ 4)).mp
      (Nat.floor_le (show 0 ≤ (M : ℝ) / F ^ 4 by positivity))
    linarith only [h, room]
  have charge : ((order : ℝ) + 1) ^ 2 * log height ≤
      count * (2 * ((order : ℝ) + 1)) * log X := by
    have le := log_le_log (Nat.cast_pos.mpr (Nat.pow_pos hp) :
      0 < ((height ^ ((order + 1) ^ 2) : ℕ) : ℝ)) (Nat.cast_le.mpr cost)
    push_cast at le
    rw [log_pow, log_pow] at le
    push_cast at le
    refine le.trans ((mul_le_mul_of_nonneg_left upper (by positivity)).trans ?_)
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg count)) (by linarith)
  have budget := locus_cost large mass
    (by linarith [Nat.cast_nonneg (α := ℝ) order] : 1 ≤ (order : ℝ) + 1)
    (Nat.cast_nonneg count) fast top many low high few charge
  have xp' : 0 < X := Nat.cast_pos.mp xp
  apply Nat.cast_lt (α := ℝ) |>.mp
  refine (log_lt_log_iff (by positivity) (Nat.cast_pos.mpr pp)).mp ?_
  refine lt_of_le_of_lt ?_ (budget.trans_le lower)
  push_cast
  rw [log_mul (by positivity) (by positivity), log_pow,
    log_mul (Nat.cast_pos.mpr hp).ne' (by positivity), log_pow]
  push_cast
  linarith only [log_le_sub_one_of_pos (show (0 : ℝ) < (order : ℝ) + 1 by positivity), top]

end RootSieve.Lines
