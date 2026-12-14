import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.Algebra.IsPrimePow
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity

noncomputable section
namespace RootSieve
open NumberField Real Finset
open scoped Classical

variable (K : Type) [Field K] [NumberField K]

def ideals (n : ℕ) := Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n}

namespace IdealSum

def fibre (n : ℕ) : Finset (Ideal (𝓞 K)) :=
  (Ring.HasFiniteQuotients.finite_absNorm_eq (S := 𝓞 K) n).toFinset

def primes (n : ℕ) : Finset (Ideal (𝓞 K)) :=
  (Ring.HasFiniteQuotients.finite_absNorm_le (S := 𝓞 K) n).toFinset.filter Prime

def bases (n : ℕ) := (primes K n).filter fun P => ∃ k : ℕ, 0 < k ∧ P.absNorm^k = n

theorem card_fibre (n : ℕ) : (fibre K n).card = ideals K n := by
  let := (Ring.HasFiniteQuotients.finite_absNorm_eq (S := 𝓞 K) n).fintype
  rw [fibre, Set.Finite.card_toFinset]
  exact Nat.card_eq_fintype_card.symm

variable {K} {P : Ideal (𝓞 K)} {n : ℕ}

theorem mem_fibre : P ∈ fibre K n ↔ P.absNorm = n := by simp [fibre]

theorem mem_primes : P ∈ primes K n ↔ P.absNorm ≤ n ∧ Prime P := by simp [primes]

theorem mem_bases : P ∈ bases K n ↔ Prime P ∧ ∃ k : ℕ, 0 < k ∧ P.absNorm^k = n := by
  rw [bases, mem_filter, mem_primes]
  refine ⟨fun h => ⟨h.1.2,h.2⟩, ?_⟩
  rintro ⟨hp,k,hk,rfl⟩
  exact ⟨⟨Nat.le_self_pow hk.ne' _,hp⟩,k,hk,rfl⟩

theorem norm_gt (hp : Prime P) : 1 < P.absNorm := by
  have h0 : P.absNorm ≠ 0 := Ideal.absNorm_eq_zero_iff.not.mpr hp.ne_zero
  have h1 : P.absNorm ≠ 1 := Ideal.absNorm_eq_one_iff.not.mpr (Ideal.isPrime_of_prime hp).ne_top
  omega

theorem norm_pow (hp : Prime P) : IsPrimePow P.absNorm := by
  let : P.IsMaximal := (Ideal.isPrime_of_prime hp).isMaximal hp.ne_zero
  obtain ⟨p,k,hk,_,prime,eq⟩ := Ideal.exists_prime_and_absNorm_eq_pow P
  exact (isPrimePow_nat_iff _).mpr ⟨p,k,prime,hk,eq.symm⟩

theorem bases_prime (K : Type) [Field K] [NumberField K] {p : ℕ} (hp : p.Prime) :
    bases K p = fibre K p := by
  ext P
  rw [mem_bases, mem_fibre]
  constructor
  · rintro ⟨prime,k,hk,eq⟩
    have dvd : P.absNorm ∣ p := eq ▸ dvd_pow_self _ hk.ne'
    exact (Nat.dvd_prime hp).mp dvd |>.resolve_left (norm_gt prime).ne'
  · intro eq
    refine ⟨UniqueFactorizationMonoid.irreducible_iff_prime.mp
      (Ideal.irreducible_of_irreducible_absNorm ?_),1,one_pos,by rw [pow_one,eq]⟩
    rw [eq]
    exact hp

end IdealSum
open IdealSum

/-- Each prime ideal contributes once at every positive power of its absolute norm. -/
def psiCoeff (n : ℕ) : ℝ := ∑ P ∈ bases K n, log P.absNorm

theorem psiCoeff_nonneg (n : ℕ) : 0 ≤ psiCoeff K n :=
  sum_nonneg fun _ _ => log_natCast_nonneg _

theorem psiCoeff_eq_zero {n : ℕ} (h : ¬ IsPrimePow n) : psiCoeff K n = 0 := by
  apply sum_eq_zero
  intro P hP
  obtain ⟨prime,k,hk,rfl⟩ := mem_bases.mp hP
  exact (h ((norm_pow prime).pow hk.ne')).elim

theorem psiCoeff_prime {p : ℕ} (hp : p.Prime) :
    psiCoeff K p = (ideals K p : ℝ) * log p := by
  rw [psiCoeff, bases_prime K hp, ← card_fibre, ← nsmul_eq_mul, ← sum_const]
  exact sum_congr rfl fun P hP => by rw [mem_fibre.mp hP]

end RootSieve
