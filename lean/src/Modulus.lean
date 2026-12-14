import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Int.GCD

namespace RootSieve

theorem coprime_factors {N : ℕ} (pos : 0 < N) (M : ℕ) :
    N.Coprime M ↔ ∀ p ∈ N.primeFactors, ¬p ∣ M := by
  constructor
  · intro co p hp
    obtain ⟨prime, dvd, _⟩ := Nat.mem_primeFactors.mp hp
    exact prime.coprime_iff_not_dvd.mp (co.of_dvd_left dvd)
  · intro h
    by_contra bad
    obtain ⟨p, hp, dvd, both⟩ := Nat.Prime.not_coprime_iff_dvd.mp bad
    exact h p (Nat.mem_primeFactors.mpr ⟨hp, dvd, pos.ne'⟩) both

theorem gcd_hit {N : ℕ} (pos : 0 < N) (z : ℤ) :
    1 < Nat.gcd z.natAbs N ↔ ∃ p ∈ N.primeFactors, (p : ℤ) ∣ z := by
  have gp := Nat.gcd_pos_of_pos_right z.natAbs pos
  rw [Nat.gcd_comm] at gp ⊢
  have eq : 1 < Nat.gcd N z.natAbs ↔ ¬ N.Coprime z.natAbs := by
    rw [Nat.coprime_iff_gcd_eq_one]
    omega
  rw [eq, coprime_factors pos]
  push Not
  simp only [← Int.natAbs_dvd_natAbs, Int.natAbs_natCast]

end RootSieve
