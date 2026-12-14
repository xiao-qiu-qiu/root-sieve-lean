import Mathlib.Data.Nat.Squarefree
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace RootSieve
open Finset Real

noncomputable def sqSum (w : ℕ → ℝ) (x : ℝ) : ℝ :=
  ∑ d ∈ (Icc 1 ⌊x⌋₊).filter Squarefree, ∏ p ∈ d.primeFactors, w p

private theorem prime_cutoff {p d : ℕ} (hp : Nat.Prime p) (hd : 0 < d) (x : ℝ) :
    p ≤ ⌊x / d⌋₊ ↔ p * d ≤ ⌊x⌋₊ := by
  rw [Nat.le_floor_iff' hp.ne_zero, Nat.le_floor_iff' (mul_ne_zero hp.ne_zero hd.ne'),
    Nat.cast_mul, le_div_iff₀ (by positivity : 0 < (d : ℝ))]

/-- Marking one prime factor of a squarefree n is equivalent to writing n = p d
with d squarefree and p not dividing d. -/
private theorem marked_prime_sum (w f : ℕ → ℝ) (x : ℝ) :
    (∑ n ∈ (Icc 1 ⌊x⌋₊).filter Squarefree,
      (∏ p ∈ n.primeFactors, w p) * ∑ p ∈ n.primeFactors, f p) =
    ∑ d ∈ (Icc 1 ⌊x⌋₊).filter Squarefree, (∏ p ∈ d.primeFactors, w p) *
      ∑ p ∈ Nat.primesLE ⌊x / d⌋₊ with ¬p ∣ d, w p * f p := by
  simp_rw [mul_sum]
  rw [sum_sigma', sum_sigma']
  symm
  refine sum_bij (fun a _ => ⟨a.2 * a.1, a.2⟩) ?_ ?_ ?_ ?_
  · rintro ⟨d, p⟩ h
    simp only [mem_sigma, mem_filter, mem_Icc, Nat.mem_primesLE] at h
    obtain ⟨⟨⟨hd, _⟩, hsq⟩, ⟨hpbound, hp⟩, hnd⟩ := h
    have hpd := Nat.mul_pos hp.pos hd
    have hs := Nat.squarefree_mul_iff.mpr ⟨hp.coprime_iff_not_dvd.mpr hnd, hp.squarefree, hsq⟩
    exact mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hpd,
      (prime_cutoff hp hd x).mp hpbound⟩, hs⟩,
      Nat.mem_primeFactors.mpr ⟨hp, dvd_mul_right _ _, hpd.ne'⟩⟩
  · rintro ⟨d, p⟩ h ⟨e, q⟩ _ he
    have hp := Nat.prime_of_mem_primesLE (mem_filter.mp (mem_sigma.mp h).2).1
    have heq : p = q := congrArg (fun a : Σ _ : ℕ, ℕ => a.2) he
    subst q
    have hm : p * d = p * e := congrArg Sigma.fst he
    rw [Nat.eq_of_mul_eq_mul_left hp.pos hm]
  · rintro ⟨n, p⟩ h
    simp only [mem_sigma, mem_filter, mem_Icc, Nat.mem_primeFactors] at h
    obtain ⟨⟨⟨_, hn⟩, hs⟩, hp, ⟨d, rfl⟩, _⟩ := h
    obtain ⟨hcop, _, hsq⟩ := Nat.squarefree_mul_iff.mp hs
    have hd := Nat.pos_of_ne_zero hsq.ne_zero
    have hdx := (Nat.le_mul_of_pos_left d hp.pos).trans hn
    refine ⟨⟨d, p⟩, mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hd, hdx⟩, hsq⟩, ?_⟩, rfl⟩
    exact mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨(prime_cutoff hp hd x).mpr hn, hp⟩,
      hp.coprime_iff_not_dvd.mp hcop⟩
  · rintro ⟨d, p⟩ h
    simp only [mem_sigma, mem_filter, Nat.mem_primesLE] at h
    obtain ⟨⟨_, hsq⟩, ⟨_, hp⟩, hnd⟩ := h
    have hnot : p ∉ d.primeFactors := fun hmem => hnd (Nat.mem_primeFactors.mp hmem).2.1
    dsimp only
    rw [Nat.primeFactors_mul hp.ne_zero hsq.ne_zero, hp.primeFactors,
      singleton_union, prod_insert hnot]
    ring

theorem sq_convolution (w : ℕ → ℝ) (x : ℝ) :
    (∑ n ∈ (Icc 1 ⌊x⌋₊).filter Squarefree, (∏ p ∈ n.primeFactors, w p) * log n) =
    ∑ d ∈ (Icc 1 ⌊x⌋₊).filter Squarefree, (∏ p ∈ d.primeFactors, w p) *
      ∑ p ∈ Nat.primesLE ⌊x / d⌋₊ with ¬p ∣ d, w p * log p := by
  rw [← marked_prime_sum w (fun p => log p) x]
  apply sum_congr rfl
  intro n hn
  have hprod := congrArg (fun k : ℕ => log (k : ℝ))
    (Nat.prod_primeFactors_of_squarefree (mem_filter.mp hn).2)
  rw [Nat.cast_prod, log_prod (fun p hp => Nat.cast_ne_zero.mpr
    (Nat.mem_primeFactors.mp hp).1.ne_zero)] at hprod
  rw [hprod]

theorem sq_convolution_error (w : ℕ → ℝ) (x : ℝ) (hw : ∀ p, 0 ≤ w p) :
    |(∑ d ∈ (Icc 1 ⌊x⌋₊).filter Squarefree, (∏ p ∈ d.primeFactors, w p) *
        ∑ p ∈ Nat.primesLE ⌊x / d⌋₊, w p * log p) -
      (∑ d ∈ (Icc 1 ⌊x⌋₊).filter Squarefree, (∏ p ∈ d.primeFactors, w p) *
        ∑ p ∈ Nat.primesLE ⌊x / d⌋₊ with ¬p ∣ d, w p * log p)| ≤
      sqSum w x * ∑ p ∈ Nat.primesLE ⌊x⌋₊, w p ^ 2 * log p := by
  have hwprod (d : ℕ) : 0 ≤ ∏ p ∈ d.primeFactors, w p := prod_nonneg fun p _ => hw p
  have hterm {p : ℕ} (hp : Nat.Prime p) : 0 ≤ w p * log p :=
    mul_nonneg (hw p) (log_nonneg (by exact_mod_cast hp.one_le))
  have hdiff (d : ℕ) :
      (∑ p ∈ Nat.primesLE ⌊x / d⌋₊, w p * log p) -
      (∑ p ∈ Nat.primesLE ⌊x / d⌋₊ with ¬p ∣ d, w p * log p) =
      ∑ p ∈ Nat.primesLE ⌊x / d⌋₊ with p ∣ d, w p * log p := by
    rw [sub_eq_iff_eq_add]
    exact (sum_filter_add_sum_filter_not _ (fun p => p ∣ d) _).symm
  rw [← sum_sub_distrib]
  simp_rw [← mul_sub, hdiff]
  rw [abs_of_nonneg (sum_nonneg fun d _ => mul_nonneg (hwprod d)
    (sum_nonneg fun p hp => hterm (Nat.prime_of_mem_primesLE (mem_filter.mp hp).1)))]
  calc
    _ ≤ ∑ d ∈ (Icc 1 ⌊x⌋₊).filter Squarefree, (∏ p ∈ d.primeFactors, w p) *
        ∑ p ∈ d.primeFactors, w p * log p := by
      apply sum_le_sum
      intro d hd
      apply mul_le_mul_of_nonneg_left _ (hwprod d)
      apply sum_le_sum_of_subset_of_nonneg
      · intro p hp
        obtain ⟨hprime, hdvd⟩ := mem_filter.mp hp
        exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primesLE hprime, hdvd,
          (mem_filter.mp hd).2.ne_zero⟩
      · exact fun p hp _ => hterm (Nat.mem_primeFactors.mp hp).1
    _ ≤ _ := by
      rw [marked_prime_sum w (fun p => w p * log p) x, sqSum, sum_mul]
      apply sum_le_sum
      intro d hd
      apply mul_le_mul_of_nonneg_left _ (hwprod d)
      simp_rw [← mul_assoc, ← sq]
      apply sum_le_sum_of_subset_of_nonneg
      · intro p hp
        obtain ⟨hbound, hprime⟩ := Nat.mem_primesLE.mp (mem_filter.mp hp).1
        have hd0 := Nat.pos_of_ne_zero (mem_filter.mp hd).2.ne_zero
        exact Nat.mem_primesLE.mpr ⟨(Nat.le_mul_of_pos_right p hd0).trans
          ((prime_cutoff hprime hd0 x).mp hbound), hprime⟩
      · intro p hp _
        exact mul_nonneg (sq_nonneg _) (log_nonneg (by exact_mod_cast
          (Nat.prime_of_mem_primesLE hp).one_le))

end RootSieve
