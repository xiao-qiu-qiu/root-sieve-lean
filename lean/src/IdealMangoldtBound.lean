import IdealMangoldtBasic
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt

noncomputable section
namespace RootSieve
open NumberField Real Finset UniqueFactorizationMonoid
open scoped Classical

variable {K : Type} [Field K] [NumberField K]

namespace IdealSum

theorem log_norm {I : Ideal (𝓞 K)} (hi : I ≠ 0) (T : Finset (Ideal (𝓞 K)))
    (sub : (normalizedFactors I).toFinset ⊆ T) (prime : ∀ P ∈ T, Prime P) :
    log I.absNorm = ∑ P ∈ T, ((normalizedFactors I).count P : ℝ) * log P.absNorm := by
  have decomp : I = ∏ P ∈ T, P ^ (normalizedFactors I).count P :=
    (Ideal.prod_normalizedFactors_eq_self hi).symm.trans (prod_multiset_count_of_subset _ T sub)
  have norm : (I.absNorm : ℝ) = ∏ P ∈ T, (P.absNorm : ℝ) ^ (normalizedFactors I).count P := by
    calc
      _ = (Ideal.absNorm (∏ P ∈ T, P ^ (normalizedFactors I).count P) : ℝ) :=
        congrArg (fun J : Ideal (𝓞 K) => (J.absNorm : ℝ)) decomp
      _ = _ := by simp only [map_prod, map_pow, Nat.cast_prod, Nat.cast_pow]
  rw [norm, log_prod]
  · exact sum_congr rfl fun _ _ => log_pow _ _
  · intro P hp
    exact pow_ne_zero _ (Nat.cast_ne_zero.mpr (zero_lt_one.trans (norm_gt (prime P hp))).ne')

theorem pow_dvd {P I : Ideal (𝓞 K)} (hp : Prime P) (hi : I ≠ 0) (k : ℕ) :
    P^k ∣ I ↔ k ≤ (normalizedFactors I).count P := by
  rw [pow_dvd_iff_le_emultiplicity, emultiplicity_eq_count_normalizedFactors hp.irreducible hi]
  simp

end IdealSum
open IdealSum

theorem psiCoeff_le_vonMangoldt (K : Type) [Field K] [NumberField K] (m : ℕ) :
    psiCoeff K m ≤ (Module.finrank ℚ K : ℝ) * ArithmeticFunction.vonMangoldt m := by
  by_cases power : IsPrimePow m
  swap
  · rw [psiCoeff_eq_zero K power, ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr power, mul_zero]
  obtain ⟨n,r,hn,hr,rfl⟩ := (isPrimePow_nat_iff m).mp power
  rw [ArithmeticFunction.vonMangoldt_apply_pow hr.ne', ArithmeticFunction.vonMangoldt_apply_prime hn]
  let I : Ideal (𝓞 K) := Ideal.span {(n : 𝓞 K)}
  have hi : I ≠ 0 := Ideal.span_singleton_eq_bot.not.mpr (Nat.cast_ne_zero.mpr hn.ne_zero)
  have sub : bases K (n^r) ⊆ (normalizedFactors I).toFinset := by
    intro P hP
    obtain ⟨hp,k,hk,eq⟩ := mem_bases.mp hP
    have mem : (n : 𝓞 K) ∈ P := by
      rw [← (Ideal.isPrime_of_prime hp).pow_mem_iff_mem _ hr, ← Nat.cast_pow, ← eq, Nat.cast_pow]
      exact Ideal.pow_mem_of_mem P P.absNorm_mem k hk
    exact Multiset.mem_toFinset.mpr ((Ideal.mem_normalizedFactors_iff hi).mpr
      ⟨Ideal.isPrime_of_prime hp, (Ideal.span_singleton_le_iff_mem P).mpr mem⟩)
  have formula := log_norm hi _ (Subset.refl _) (fun P hp =>
    prime_of_normalized_factor P (Multiset.mem_toFinset.mp hp))
  have target : log I.absNorm = (Module.finrank ℚ K : ℝ) * log n := by
    rw [show I = Ideal.span {(n : 𝓞 K)} from rfl, Ideal.absNorm_span_natCast,
      RingOfIntegers.rank, Nat.cast_pow, log_pow]
  rw [← target, formula]
  refine (sum_le_sum_of_subset_of_nonneg (f := fun P : Ideal (𝓞 K) => log P.absNorm)
    sub (fun _ _ _ => log_natCast_nonneg _)).trans ?_
  apply sum_le_sum
  intro P hp
  apply le_mul_of_one_le_left (log_natCast_nonneg _)
  exact_mod_cast Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hp)

theorem psiCoeff_le (K : Type) [Field K] [NumberField K] (n : ℕ) :
    psiCoeff K n ≤ (Module.finrank ℚ K : ℝ) * log n :=
  (psiCoeff_le_vonMangoldt K n).trans
    (mul_le_mul_of_nonneg_left ArithmeticFunction.vonMangoldt_le_log (Nat.cast_nonneg _))

end RootSieve
