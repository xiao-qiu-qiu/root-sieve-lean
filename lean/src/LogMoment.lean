import Mathlib.NumberTheory.Chebyshev

namespace RootSieve
open Finset Real

/-- Each unit interval of log p contributes at most e log 4. -/
private theorem log_moment_block (P : Finset ℕ) (i : ℕ)
    (hP : ∀ p ∈ P, Nat.Prime p ∧ ⌊log (p : ℝ)⌋₊ = i) :
    ∑ p ∈ P, log (p : ℝ) / p ≤ exp 1 * log 4 := by
  apply le_of_mul_le_mul_left _ (exp_pos (i : ℝ))
  rw [mul_sum]
  calc
    _ ≤ ∑ p ∈ P, log (p : ℝ) := by
      apply sum_le_sum
      intro p hp
      obtain ⟨hprime, hi⟩ := hP p hp
      have hp0 : 0 < (p : ℝ) := by exact_mod_cast hprime.pos
      have hlog : 0 ≤ log (p : ℝ) := log_nonneg (by exact_mod_cast hprime.one_le)
      rw [← mul_div_assoc, div_le_iff₀ hp0, mul_comm (log (p : ℝ)), ← hi]
      exact mul_le_mul_of_nonneg_right ((le_log_iff_exp_le hp0).mp (Nat.floor_le hlog)) hlog
    _ ≤ Chebyshev.theta (exp (i + 1 : ℝ)) := by
      rw [Chebyshev.theta_eq_sum_primesLE]
      apply sum_le_sum_of_subset_of_nonneg
      · intro p hp
        obtain ⟨hprime, hi⟩ := hP p hp
        refine Nat.mem_primesLE.mpr ⟨Nat.le_floor ?_, hprime⟩
        rw [← hi, ← log_le_iff_le_exp (by exact_mod_cast hprime.pos : 0 < (p : ℝ))]
        exact (Nat.lt_floor_add_one _).le
      · intro p hp _
        exact log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primesLE hp).one_le)
    _ ≤ log 4 * exp (i + 1 : ℝ) := Chebyshev.theta_le_log4_mul_x (exp_pos _).le
    _ = exp i * (exp 1 * log 4) := by rw [exp_add]; ring

theorem log_moment : ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 2 ≤ x →
    ∑ p ∈ Nat.primesLE ⌊x⌋₊, log p / p ≤ C * log x := by
  have htwo : 0 < log 2 := log_pos (by norm_num)
  have hC : 0 < exp 1 * log 4 := mul_pos (exp_pos _) (log_pos (by norm_num))
  refine ⟨exp 1 * log 4 * (1 + 1 / log 2), by positivity, ?_⟩
  intro x hx
  have hlog := log_le_log (by norm_num : (0 : ℝ) < 2) hx
  have hindex : ∀ p ∈ Nat.primesLE ⌊x⌋₊, ⌊log (p : ℝ)⌋₊ ∈ range (⌊log x⌋₊ + 1) := by
    intro p hp
    have hp0 : 0 < (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primesLE hp).pos
    have hpx := (Nat.le_floor_iff (by linarith : 0 ≤ x)).mp (Nat.le_of_mem_primesLE hp)
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono (log_le_log hp0 hpx)))
  rw [← sum_fiberwise_of_maps_to hindex]
  calc
    _ ≤ ∑ _i ∈ range (⌊log x⌋₊ + 1), exp 1 * log 4 := by
      apply sum_le_sum
      intro i _
      apply log_moment_block _ i
      intro p hp
      exact ⟨Nat.prime_of_mem_primesLE (mem_filter.mp hp).1, (mem_filter.mp hp).2⟩
    _ = exp 1 * log 4 * ((⌊log x⌋₊ : ℝ) + 1) := by
      rw [sum_const, card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one, mul_comm]
    _ ≤ _ := by
      rw [mul_assoc (exp 1 * log 4), add_mul, one_mul, one_div, ← div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left (add_le_add (Nat.floor_le (htwo.le.trans hlog))
        ((one_le_div htwo).mpr hlog)) hC.le

end RootSieve
