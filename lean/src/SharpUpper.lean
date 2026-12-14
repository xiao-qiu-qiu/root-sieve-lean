import FirstMoment
import SharpCost
import DenominatorAsymptotic

namespace RootSieve
open Real Polynomial Filter

theorem sharp_inverse {f : ℤ[X]} (hf : NoFixedPrime f) {a D : ℝ} (ha : 0 < a)
    (asym : ∀ t : ℝ, 1 ≤ t → |sqSum (ratio f) (exp t) - a * t| ≤ D) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ m : ℕ in atTop, ∀ (R : Table) (b : ℤ), Full f R →
      (a * log m / 2 - K) * (survivors R b m).card ≤ m := by
  obtain ⟨B, hb, moment⟩ := first_moment (ratio_nonneg hf) ha asym
  have log8 : 0 < log 8 := log_pos (by norm_num)
  refine ⟨a * log 8 / 2 + |D| + 2 * B, by positivity, ?_⟩
  have tend : Tendsto (fun n : ℕ => log n) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (2 : ℕ), tend.eventually_ge_atTop (log 8 + 2)]
    with m hm lg R b full
  let Q := Nat.sqrt (m / 2)
  have q : 1 ≤ Q := Nat.le_sqrt.mpr (by omega)
  have qp : 0 < (Q : ℝ) := by exact_mod_cast (show 0 < Q from q)
  have level : Q ^ 2 < m := by
    have h : Q * Q ≤ m / 2 := Nat.sqrt_le _
    rw [sq]
    omega
  have cover : m ≤ 8 * Q^2 := by
    have h : m / 2 < (Q + 1) * (Q + 1) := Nat.sqrt_lt.mp (Nat.lt_succ_self Q)
    nlinarith [show m ≤ 2 * (m / 2) + 1 by omega]
  have logs := log_le_log (show (0 : ℝ) < m by exact_mod_cast (show 0 < m by omega))
    (show (m : ℝ) ≤ 8 * (Q : ℝ)^2 by exact_mod_cast cover)
  rw [log_mul (by norm_num) (by positivity), log_pow, Nat.cast_ofNat] at logs
  have hd := (abs_le.mp (asym (log Q) (by linarith))).1
  rw [exp_log qp, sqSum, Nat.floor_natCast] at hd
  apply le_trans _ (sharp_cost hf full b q level hb (moment Q q))
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  unfold denominator
  linarith only [hd, le_abs_self D, mul_le_mul_of_nonneg_left logs ha.le]

theorem sharp_upper {f : ℤ[X]} (hf : NoFixedPrime f) {a D : ℝ} (ha : 0 < a)
    (asym : ∀ t : ℝ, 1 ≤ t → |sqSum (ratio f) (exp t) - a * t| ≤ D) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ m : ℕ in atTop, ∀ (R : Table) (b : ℤ), Full f R →
      a * log m ^ 2 * (survivors R b m).card / m ≤ 2 * log m + K := by
  obtain ⟨C, hc, bound⟩ := sharp_inverse hf ha asym
  refine ⟨8 * C / a, by positivity, ?_⟩
  have tend : Tendsto (fun n : ℕ => log n) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [bound, eventually_ge_atTop (2 : ℕ), tend.eventually_ge_atTop (4*C/a)]
    with m h hm lg R b full
  have mp : (1 : ℝ) < m := by exact_mod_cast hm
  have lp := log_pos mp
  have h1 := h R b full
  have h2 := mul_le_mul_of_nonneg_right ((div_le_iff₀ ha).mp lg)
    (Nat.cast_nonneg (survivors R b m).card)
  have h3 : a * log m * (survivors R b m).card ≤ 4 * m := by linarith only [h1, h2]
  rw [div_le_iff₀ (zero_lt_one.trans mp)]
  field_simp
  linarith only [mul_le_mul_of_nonneg_left h3 hc.le,
    mul_le_mul_of_nonneg_left h1 (mul_pos ha lp).le]

end RootSieve
