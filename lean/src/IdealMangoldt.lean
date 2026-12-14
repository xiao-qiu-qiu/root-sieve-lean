import IdealMangoldtPowers

noncomputable section
namespace RootSieve
open NumberField Real Finset IdealSum
open scoped Classical

variable (K : Type) [Field K] [NumberField K]

private theorem fibre_mul {n m : ℕ} (D : Ideal (𝓞 K)) (hd : D ≠ 0)
    (eq : m * D.absNorm = n) :
    ((IdealSum.fibre K n).filter fun I => D ∣ I).card = ideals K m := by
  have nz : D.absNorm ≠ 0 := Ideal.absNorm_eq_zero_iff.not.mpr hd
  have image : ((IdealSum.fibre K n).filter fun I => D ∣ I) =
      (IdealSum.fibre K m).image (fun J => J*D) := by
    ext I
    rw [mem_filter, mem_fibre, mem_image]
    constructor
    · rintro ⟨hi,J,rfl⟩
      rw [map_mul, mul_comm] at hi
      exact ⟨J, mem_fibre.mpr (mul_right_cancel₀ nz (hi.trans eq.symm)), mul_comm _ _⟩
    · rintro ⟨J,hj,rfl⟩
      exact ⟨by rw [map_mul,mem_fibre.mp hj,eq],dvd_mul_left _ _⟩
  rw [image, card_image_of_injective _ (fun _ _ h => mul_right_cancel₀ hd h), card_fibre]

private theorem divisor_sum {n : ℕ} (hn : n ≠ 0) (D : Ideal (𝓞 K)) (hd : D ≠ 0) (w : ℝ) :
    (∑ d ∈ n.divisorsAntidiagonal, (ideals K d.1 : ℝ) *
      (if D.absNorm = d.2 then w else 0)) =
    ∑ I ∈ IdealSum.fibre K n, if D ∣ I then w else 0 := by
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  by_cases dvd : D.absNorm ∣ n
  · obtain ⟨m,hm⟩ := dvd
    have eq : m * D.absNorm = n := (mul_comm _ _).trans hm.symm
    rw [sum_eq_single_of_mem (m,D.absNorm) (Nat.mem_divisorsAntidiagonal.mpr ⟨eq,hn⟩),
      fibre_mul K D hd eq]
    · simp
    intro d hd' ne
    have miss : D.absNorm ≠ d.2 := by
      intro h
      have both := (Nat.mem_divisorsAntidiagonal.mp hd').1
      rw [← h] at both
      exact ne (Prod.ext (mul_right_cancel₀ (Ideal.absNorm_eq_zero_iff.not.mpr hd)
        (both.trans eq.symm)) h.symm)
    rw [ite_eq_right miss, mul_zero]
  · have empty : ((IdealSum.fibre K n).filter fun I => D ∣ I) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro I hI
      obtain ⟨hi,div⟩ := mem_filter.mp hI
      exact dvd ((mem_fibre.mp hi) ▸ map_dvd Ideal.absNorm div)
    rw [empty,card_empty,Nat.cast_zero,zero_mul]
    apply sum_eq_zero
    intro d hd'
    have miss : D.absNorm ≠ d.2 := fun h => dvd
      ⟨d.1, (Nat.mem_divisorsAntidiagonal.mp hd').1.symm.trans (by rw [h,mul_comm])⟩
    rw [ite_eq_right miss, mul_zero]

/-- The Dirichlet convolution of ideal counts and the prime-ideal-power weights. -/
theorem ideals_conv_psiCoeff (n : ℕ) :
    (∑ d ∈ n.divisorsAntidiagonal, (ideals K d.1 : ℝ) * psiCoeff K d.2) =
      (ideals K n : ℝ) * log n := by
  by_cases zero : n = 0
  · simp [zero]
  calc
    _ = ∑ d ∈ n.divisorsAntidiagonal, ∑ t ∈ powers K n, (ideals K d.1 : ℝ) *
        (if t.1.absNorm ^ t.2 = d.2 then log t.1.absNorm else 0) := by
      apply sum_congr rfl
      intro d hd
      have le : d.2 ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero zero)
        ((Nat.mem_divisorsAntidiagonal.mp hd).1 ▸ dvd_mul_left _ _)
      rw [coeff_powers K le, mul_sum]
    _ = ∑ t ∈ powers K n, ∑ I ∈ IdealSum.fibre K n, if t.1^t.2 ∣ I then log t.1.absNorm else 0 := by
      rw [sum_comm]
      apply sum_congr rfl
      intro t ht
      have prime := (mem_primes.mp (mem_product.mp ht).1).2
      simpa only [map_pow] using divisor_sum K zero (t.1^t.2)
        (pow_ne_zero _ prime.ne_zero) (log t.1.absNorm)
    _ = ∑ _I ∈ IdealSum.fibre K n, log n := by
      rw [sum_comm]
      exact sum_congr rfl fun _ hI => (log_powers K zero hI).symm
    _ = _ := by rw [sum_const, card_fibre, nsmul_eq_mul]

end RootSieve
