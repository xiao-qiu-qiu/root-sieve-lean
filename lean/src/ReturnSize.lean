import ReturnFlow

namespace RootSieve.Signed.Node
open Real Polynomial

noncomputable def restart (n : Node) : ℕ := ⌈exp n.h⌉₊ - 1

variable {f : ℤ[X]} {X : ℕ} {b : ℝ} {n : Node}

private theorem restart_interval (n : Node) :
    (n.restart : ℝ) < exp n.h ∧ exp n.h ≤ n.restart + 1 := by
  have hc := Nat.ceil_pos.mpr (exp_pos n.h)
  rw [← Nat.lt_ceil, ← Nat.cast_one (R := ℝ), ← Nat.cast_add, ← Nat.ceil_le]
  unfold restart
  omega

private theorem Valid.restart_ratio (valid : Valid f X b n) :
    exp n.h = (X : ℝ) / n.d := by
  rw [valid.height, exp_log (div_pos valid.xpos (by exact_mod_cast valid.dpos))]

theorem Valid.restart_eq (valid : Valid f X b n) : n.restart = (X - 1) / n.d := by
  have xp : 0 < X := by exact_mod_cast valid.xpos
  have dp : 0 < (n.d : ℝ) := by exact_mod_cast valid.dpos
  have hi := restart_interval n
  rw [valid.restart_ratio, lt_div_iff₀ dp, div_le_iff₀ dp] at hi
  have lt : n.restart * n.d < X := by exact_mod_cast hi.1
  have le : X ≤ (n.restart + 1) * n.d := by exact_mod_cast hi.2
  apply le_antisymm
  · rw [Nat.le_div_iff_mul_le valid.dpos]
    omega
  · rw [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul valid.dpos, Nat.succ_eq_add_one]
    omega

theorem Valid.restart_bounds (valid : Valid f X b n) (hb : 16 ≤ b) :
    n.h - log 2 ≤ log n.restart ∧ log n.restart ≤ n.h ∧
      n.restart ≤ n.m ∧ n.m ≤ n.restart + 1 := by
  obtain ⟨lt, le⟩ := restart_interval n
  have hh : 16 ≤ n.h := hb.trans (valid.bv.trans valid.vh)
  have rp : 1 ≤ (n.restart : ℝ) := by linarith [add_one_le_exp n.h]
  have pos := zero_lt_one.trans_le rp
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [le_log_iff_exp_le pos, exp_sub, exp_log (by norm_num : (0 : ℝ) < 2)]
    linarith
  · exact (log_le_iff_le_exp pos).mpr lt.le
  · have low := (abs_le.mp valid.frame.error).1
    have h : (n.restart : ℝ) < n.m + 1 := by linarith
    have h' : n.restart < n.m + 1 := by exact_mod_cast h
    omega
  · obtain ⟨y, _, hy, heq⟩ := valid.frame
    rw [heq, Nat.ceil_le, Nat.cast_add, Nat.cast_one]
    linarith

theorem Valid.restart_shrink (valid : Valid f X b n) (hb : 16 ≤ b) (stop : n.stopped) :
    b - log 2 ≤ log n.restart ∧ log n.restart ≤ 3 / 5 * log X ∧ n.restart < X := by
  obtain ⟨low, high, _⟩ := valid.restart_bounds hb
  obtain ⟨bh, hx⟩ := valid.shrink stop
  refine ⟨by linarith, high.trans hx, ?_⟩
  have xp : 0 < X := by exact_mod_cast valid.xpos
  rw [valid.restart_eq]
  exact lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)

/-- Each stopped node divides the incoming error by at least two and adds at most one. -/
theorem round_step {m D : ℕ} (valid : Valid f X b n) (stop : n.stopped) (_dp : 0 < D)
    (low : 0 ≤ (m : ℝ) / D - X) (high : (m : ℝ) / D - X ≤ 2) :
    0 ≤ (m : ℝ) / (D * n.d : ℕ) - n.restart ∧
      (m : ℝ) / (D * n.d : ℕ) - n.restart ≤ 2 := by
  have dn : 2 ≤ n.d := by have := valid.dpos; have := stop.1; omega
  have d2 : 2 ≤ (n.d : ℝ) := by exact_mod_cast dn
  have nd : 0 < (n.d : ℝ) := by linarith
  have hi := restart_interval n
  rw [valid.restart_ratio, lt_div_iff₀ nd, div_le_iff₀ nd] at hi
  rw [Nat.cast_mul, ← div_div, sub_nonneg, le_div_iff₀ nd,
    sub_le_iff_le_add, div_le_iff₀ nd]
  constructor <;> linarith

end RootSieve.Signed.Node
