import Middle

namespace RootSieve
open Finset Real Polynomial

theorem scaled_tail {k Z m B : ℕ} {L : ℝ} (hl : 2 ≤ L)
    (low : (k : ℝ) * L ^ 3 / 2 ≤ Z) (hi : (k : ℝ) * L ^ 3 ≤ m) :
    ((k * (B * (m / Z + 1)) : ℕ) : ℝ) ≤ (3 * B / L) * (m / L ^ 2) := by
  have lp : 0 < L := by linarith
  have hdiv : (↑(m / Z : ℕ) : ℝ) * Z ≤ m := by exact_mod_cast Nat.div_mul_le_self m Z
  have hmul := mul_le_mul_of_nonneg_left low (Nat.cast_nonneg (m / Z))
  have h : (k : ℝ) * ((↑(m / Z : ℕ) : ℝ) + 1) * L ^ 3 ≤ 3 * m := by
    linarith only [hmul, hdiv, hi]
  push_cast
  field_simp
  linarith only [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg B : (0 : ℝ) ≤ B)]

theorem combined_cost {f : ℤ[X]} {R : Table} {P : Finset ℕ} {k m Z : ℕ} {L C W : ℝ}
    (a : ℤ) (hf : NoFixedPrime f) (full : Full f R) (hc : 0 < C) (upper : SqrtUpper f C)
    (hk : P.card ≤ k) (primes : ∀ p ∈ P, Nat.Prime p) (hm : 2 ≤ m)
    (hl : 2 ≤ L) (gap : L/4 ≤ log m - log Z) (hz : 1 ≤ Z)
    (low : (k : ℝ) * L ^ 3 / 2 ≤ Z) (hi : (k : ℝ) * L ^ 3 ≤ m)
    (mass : ∀ Q : Finset ℕ, (∀ p ∈ Q, Nat.Prime p ∧ m ≤ p^2 ∧ p ≤ Z) →
      ∑ p ∈ Q, (p : ℝ)⁻¹ ≤ W / L) :
    ((∑ p ∈ P.filter (fun p => m ≤ p ^ 2), loss R a m p : ℕ) : ℝ) ≤
      (8 * f.natDegree * C * W + 3 * f.natDegree / L) * (m / L ^ 2) := by
  let Q := P.filter fun p => m ≤ p ^ 2
  let M := Q.filter fun p => p ≤ Z
  have lp : 0 < L := by linarith
  have mem (p : ℕ) (h : p ∈ M) : Nat.Prime p ∧ m ≤ p^2 ∧ p ≤ Z := by
    obtain ⟨hp, le⟩ := mem_filter.mp h
    obtain ⟨hP, large⟩ := mem_filter.mp hp
    exact ⟨primes p hP, large, le⟩
  have mid : ((∑ p ∈ M, loss R a m p : ℕ) : ℝ) ≤
      8 * f.natDegree * C * W * (m / L ^ 2) := by
    rw [Nat.cast_sum]
    calc
      _ ≤ ∑ p ∈ M, (8 * f.natDegree * C * m / L) * (p : ℝ)⁻¹ := by
        apply sum_le_sum
        intro p h
        obtain ⟨hp, large, le⟩ := mem p h
        exact middle_loss a hf full hc upper hp large le hm hl gap
      _ ≤ 8 * f.natDegree * C * m / L * (W / L) := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (mass M mem) (by positivity)
      _ = _ := by ring
  have tail := tail_cost (P := Q) (R := R) (B := f.natDegree) a m hz
    ((card_filter_le ..).trans hk) (fun p h => by
      have hp := primes p (mem_filter.mp h).1
      exact (full p hp).trans_le (local_bounds hf hp).1)
  rw [← sum_filter_add_sum_filter_not Q (fun p => p ≤ Z), Nat.cast_add, add_mul]
  simp only [not_le]
  exact add_le_add mid ((Nat.cast_le.mpr tail).trans (scaled_tail hl low hi))

end RootSieve
