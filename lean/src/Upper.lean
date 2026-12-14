import EulerBound
import Covering
import RootMertens

namespace RootSieve
open Finset Real Polynomial Filter

theorem upper_of_harmonic {f : ℤ[X]} (hf : NoFixedPrime f) (harm : RootHarmonic f) :
    ∃ C : ℝ, 0 < C ∧ SqrtUpper f C := by
  obtain ⟨b, hb, bound⟩ := denominator_lower hf harm
  obtain ⟨N, hn⟩ := eventually_atTop.mp bound
  let M := 2 * (N + 4) ^ 2
  refine ⟨max (12 / b) (log M), lt_of_lt_of_le (by positivity) (le_max_left ..), ?_⟩
  intro m hm T full
  have mp : 1 < (m : ℝ) := by exact_mod_cast hm
  have lp := log_pos mp
  apply (le_div_iff₀ lp).mpr
  by_cases h : m < M
  · have size : (survivors T 0 m).card ≤ m := by
      classical
      exact (card_filter_le ..).trans_eq (card_range _)
    rw [mul_comm _ (log m)]
    exact mul_le_mul ((log_le_log (zero_lt_one.trans mp) (Nat.cast_le.mpr h.le)).trans
      (le_max_right ..)) (Nat.cast_le.mpr size) (Nat.cast_nonneg _) (by positivity)
  let Q := Nat.sqrt (m / 2)
  have low : N + 4 ≤ Q := Nat.le_sqrt.mpr (by unfold M at h; rw [sq] at h; omega)
  have high : Q ^ 2 < m := by
    have := Nat.sqrt_le (m / 2)
    change Q * Q ≤ m / 2 at this
    rw [sq]
    omega
  have cover : m ≤ Q ^ 4 := by
    have next : m / 2 < (Q + 1)^2 := by rw [sq]; exact Nat.sqrt_lt.mp (Nat.lt_succ_self Q)
    have q4 : 4 ≤ Q := by omega
    have hh : 2 * (Q + 1) ≤ Q ^ 2 := by nlinarith
    nlinarith [Nat.pow_le_pow_left hh 2, show m ≤ 2 * (m / 2) + 1 by omega]
  have logs : log m ≤ 4 * log Q := by
    have := log_le_log (zero_lt_one.trans mp) (show (m : ℝ) ≤ (Q : ℝ) ^ 4 by exact_mod_cast cover)
    simpa only [log_pow, Nat.cast_ofNat] using this
  have den := hn Q (by omega)
  have main := denominator_bound hf full 0 (Q := Q) (by omega) high
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_left ..) (Nat.cast_nonneg m))
  rw [div_mul_eq_mul_div, le_div_iff₀ hb]
  have aux := (mul_le_mul_of_nonneg_right den (Nat.cast_nonneg _)).trans main
  linarith only [aux, mul_le_mul_of_nonneg_right logs
    (mul_nonneg (Nat.cast_nonneg (survivors T 0 m).card) hb.le)]

theorem saving_of_harmonic {f : ℤ[X]} (hf : NoFixedPrime f) (harm : RootHarmonic f)
    {A : ℝ} (ha : 0 < A) (lower : SqrtLower f A) : Saving f := by
  obtain ⟨C, hc, upper⟩ := upper_of_harmonic hf harm
  exact saving_of_sqrt hf ha hc upper lower

end RootSieve
