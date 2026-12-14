import IdealMangoldtBound

noncomputable section
namespace RootSieve.IdealSum
open NumberField Real Finset UniqueFactorizationMonoid
open scoped Classical

variable (K : Type) [Field K] [NumberField K]

def powers (n : ℕ) := primes K n ×ˢ Icc 1 n

theorem coeff_powers {m n : ℕ} (le : m ≤ n) :
    psiCoeff K m = ∑ t ∈ powers K n,
      if t.1.absNorm^t.2 = m then log t.1.absNorm else 0 := by
  rw [powers, sum_product, psiCoeff]
  have sub : bases K m ⊆ primes K n := by
    intro P hP
    obtain ⟨low,prime⟩ := mem_primes.mp (mem_filter.mp hP).1
    exact mem_primes.mpr ⟨low.trans le,prime⟩
  rw [← sum_subset sub (f := fun P => ∑ k ∈ Icc 1 n,
    if P.absNorm ^ k = m then log P.absNorm else 0) (by
      intro P hP missing
      apply sum_eq_zero
      intro k hk
      exact ite_eq_right fun eq => missing (mem_bases.mpr
        ⟨(mem_primes.mp hP).2,k,(mem_Icc.mp hk).1,eq⟩))]
  apply sum_congr rfl
  intro P hP
  obtain ⟨prime,k,hk,eq⟩ := mem_bases.mp hP
  have bound : k ≤ n := (Nat.lt_pow_self (norm_gt prime)).le.trans (eq.le.trans le)
  rw [sum_eq_single_of_mem k (mem_Icc.mpr ⟨hk,bound⟩), ite_eq_left eq]
  intro j _ ne
  exact ite_eq_right fun h => ne ((pow_right_strictMono₀ (norm_gt prime)).injective (h.trans eq.symm))

theorem log_powers {n : ℕ} (hn : n ≠ 0) {I : Ideal (𝓞 K)} (hI : I ∈ fibre K n) :
    log n = ∑ t ∈ powers K n, if t.1^t.2 ∣ I then log t.1.absNorm else 0 := by
  have eq := mem_fibre.mp hI
  have hi : I ≠ 0 := Ideal.absNorm_eq_zero_iff.not.mp (eq.trans_ne hn)
  have small {P : Ideal (𝓞 K)} (dvd : P ∣ I) : P.absNorm ≤ n :=
    Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (eq ▸ map_dvd Ideal.absNorm dvd)
  have sub : (normalizedFactors I).toFinset ⊆ primes K n := by
    intro P hp
    have mem := Multiset.mem_toFinset.mp hp
    exact mem_primes.mpr ⟨small (dvd_of_mem_normalizedFactors mem),prime_of_normalized_factor P mem⟩
  have formula := log_norm hi _ sub (fun _ hp => (mem_primes.mp hp).2)
  rw [eq] at formula
  rw [formula, powers, sum_product]
  apply sum_congr rfl
  intro P hP
  have hp := (mem_primes.mp hP).2
  let k := (normalizedFactors I).count P
  have le : k ≤ n := by
    have low := small ((pow_dvd hp hi k).mpr le_rfl)
    rw [map_pow] at low
    exact (Nat.lt_pow_self (norm_gt hp)).le.trans low
  have same : (Icc 1 n).filter (fun j => P^j ∣ I) = Icc 1 k := by
    ext j
    simp only [mem_filter, mem_Icc, pow_dvd hp hi]
    omega
  rw [← sum_filter, same]
  change (k : ℝ) * log P.absNorm = ∑ _j ∈ Icc 1 k, log P.absNorm
  rw [sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]

end RootSieve.IdealSum
