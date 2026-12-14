import Mathlib.NumberTheory.Chebyshev

namespace RootSieve
open Finset Real

/-- Chebyshev bounds the weighted reciprocal sum on one unit interval of log p. -/
private theorem prime_mass_block (Q : Finset ℕ) {L x : ℝ} (hL : 1 < L) (hx : 0 < x)
    (hQ : ∀ p ∈ Q, Nat.Prime p ∧ L ≤ p ∧ x ≤ p ∧ (p : ℝ) ≤ x * exp 1) :
    ∑ p ∈ Q, (p : ℝ)⁻¹ * log L ≤ exp 1 * log 4 := by
  apply le_of_mul_le_mul_left _ hx
  rw [mul_sum]
  calc
    _ ≤ ∑ p ∈ Q, log (p : ℝ) := by
      apply sum_le_sum
      intro p hp
      obtain ⟨_, hLp, hxp, _⟩ := hQ p hp
      rw [← mul_assoc, ← div_eq_mul_inv]
      exact (mul_le_of_le_one_left (log_pos hL).le
        ((div_le_one (hx.trans_le hxp)).mpr hxp)).trans
        (log_le_log (zero_lt_one.trans hL) hLp)
    _ ≤ Chebyshev.theta (x * exp 1) := by
      unfold Chebyshev.theta
      apply sum_le_sum_of_subset_of_nonneg
      · intro p hp
        obtain ⟨hprime, _, _, hupper⟩ := hQ p hp
        exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hprime.pos, Nat.le_floor hupper⟩, hprime⟩
      · intro p hp _
        exact log_nonneg (by exact_mod_cast (mem_filter.mp hp).2.one_le)
    _ ≤ log 4 * (x * exp 1) := Chebyshev.theta_le_log4_mul_x (by positivity)
    _ = x * (exp 1 * log 4) := by ring

/-- Bound the reciprocal sum over any finite set of primes in the closed interval [L, U]. -/
theorem prime_mass : ∃ C : ℝ, 0 < C ∧ ∀ (P : Finset ℕ) (L U : ℝ), 1 < L → L ≤ U →
    (∀ p ∈ P, Nat.Prime p ∧ L ≤ p ∧ (p : ℝ) ≤ U) →
    ∑ p ∈ P, (p : ℝ)⁻¹ ≤ C * (1 + log U - log L) / log L := by
  have hC : 0 < exp 1 * log 4 := mul_pos (exp_pos _) (log_pos (by norm_num))
  refine ⟨_, hC, ?_⟩
  intro P L U hL hLU hP
  have hL0 := zero_lt_one.trans hL
  let index (p : ℕ) := ⌊log (p : ℝ) - log L⌋₊
  let n := ⌊log U - log L⌋₊
  have hindex : ∀ p ∈ P, index p ∈ range (n + 1) := by
    intro p hp
    obtain ⟨_, hLp, hpU⟩ := hP p hp
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono
      (sub_le_sub (log_le_log (hL0.trans_le hLp) hpU) le_rfl)))
  rw [le_div_iff₀ (log_pos hL), sum_mul, ← sum_fiberwise_of_maps_to hindex]
  calc
    _ ≤ ∑ _i ∈ range (n + 1), exp 1 * log 4 := by
      apply sum_le_sum
      intro i _
      apply prime_mass_block _ hL (exp_pos (log L + i))
      intro p hp
      obtain ⟨hpP, hi⟩ := mem_filter.mp hp
      obtain ⟨hprime, hLp, _⟩ := hP p hpP
      have hp0 := hL0.trans_le hLp
      refine ⟨hprime, hLp, ?_, ?_⟩
      · rw [← hi, ← le_log_iff_exp_le hp0, add_comm]
        exact le_sub_iff_add_le.mp (Nat.floor_le (sub_nonneg.mpr (log_le_log hL0 hLp)))
      · rw [← hi, ← exp_add, ← log_le_iff_le_exp hp0]
        dsimp [index]
        linarith [Nat.lt_floor_add_one (log (p : ℝ) - log L)]
    _ = exp 1 * log 4 * ((n : ℝ) + 1) := by
      rw [sum_const, card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one, mul_comm]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ hC.le
      dsimp [n]
      linarith [Nat.floor_le (sub_nonneg.mpr (log_le_log hL0 hLU))]

end RootSieve
