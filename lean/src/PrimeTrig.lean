import H2ANT.DirichletLFunctions.ZeroFreeRegion

open Complex
noncomputable section
namespace RootSieve.PrimeSeries

def atHeight (σ t : ℝ) : ℂ := (σ : ℂ) + (t : ℂ) * I

@[simp] theorem realPart (σ t : ℝ) : (atHeight σ t).re = σ := by simp [atHeight]
@[simp] theorem imagPart (σ t : ℝ) : (atHeight σ t).im = t := by simp [atHeight]
@[simp] theorem height_zero (σ : ℝ) : atHeight σ 0 = σ := by simp [atHeight]

def coeff (b : ℕ → ℝ) (n : ℕ) : ℂ := b n

private theorem positive_term (b : ℕ → ℝ) (hb : ∀ n, 0 ≤ b n) (σ t : ℝ) (n : ℕ) :
    0 ≤ 3 * (LSeries.term (coeff b) σ n).re +
      4 * (LSeries.term (coeff b) (atHeight σ t) n).re +
        (LSeries.term (coeff b) (atHeight σ (2*t)) n).re := by
  by_cases zero : n = 0
  · simp [zero, LSeries.term]
  have np : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero zero)
  have nz : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr zero
  let u := (n : ℂ) ^ (-(t : ℂ) * I)
  have norm : ‖u‖ = 1 := by
    unfold u
    rw [norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero zero)]
    simp
  have unit := Complex.normSq_eq_norm_sq u
  rw [Complex.normSq_apply, norm, one_pow] at unit
  have trig : 0 ≤ 3 + 4 * u.re + (u ^ 2).re := by
    rw [sq, Complex.mul_re]
    nlinarith only [unit, sq_nonneg (u.re + 1)]
  have first : (n : ℂ) ^ (-(σ : ℂ)) = (((n : ℝ) ^ (-σ) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_neg, Complex.ofReal_cpow np.le]
  have shift : (n : ℂ) ^ (-atHeight σ t) = (n : ℂ) ^ (-(σ : ℂ)) * u := by
    rw [show -atHeight σ t = -(σ : ℂ) + -(t : ℂ) * I by unfold atHeight; ring,
      Complex.cpow_add _ _ nz]
  have twice : (n : ℂ) ^ (-atHeight σ (2*t)) = (n : ℂ) ^ (-(σ : ℂ)) * u ^ 2 := by
    rw [show -atHeight σ (2*t) = -(σ : ℂ) + (-(t : ℂ) * I + -(t : ℂ) * I) by
      unfold atHeight; push_cast; ring, Complex.cpow_add _ _ nz, Complex.cpow_add _ _ nz, sq]
  simp only [LSeries.term_of_ne_zero zero, div_eq_mul_inv, ← Complex.cpow_neg, shift, twice,
    first, coeff, ← mul_assoc, ← Complex.ofReal_mul, Complex.ofReal_re, Complex.re_ofReal_mul]
  convert mul_nonneg (mul_nonneg (hb n) (Real.rpow_nonneg np.le (-σ))) trig using 1
  ring

theorem three_four_one {b : ℕ → ℝ} (hb : ∀ n, 0 ≤ b n)
    (sum : ∀ {s : ℂ}, 1 < s.re → LSeriesSummable (coeff b) s)
    {σ : ℝ} (hσ : 1 < σ) (t : ℝ) :
    0 ≤ 3 * (LSeries (coeff b) σ).re + 4 * (LSeries (coeff b) (atHeight σ t)).re +
      (LSeries (coeff b) (atHeight σ (2*t))).re := by
  have reSum (z : ℂ) (hz : 1 < z.re) :
      HasSum (fun n => (LSeries.term (coeff b) z n).re) (LSeries (coeff b) z).re :=
    Complex.reCLM.hasSum (sum hz).hasSum
  have h0 := reSum σ hσ
  have h1 := reSum (atHeight σ t) (by simpa)
  have h2 := reSum (atHeight σ (2*t)) (by simpa)
  rw [← (((h0.mul_left 3).add (h1.mul_left 4)).add h2).tsum_eq]
  exact tsum_nonneg (positive_term b hb σ t)

end RootSieve.PrimeSeries
