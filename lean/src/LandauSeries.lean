import LandauSeriesBound

namespace RootSieve.Landau
open Finset
noncomputable section

def regular (w : ℕ → ℝ) (κ : ℝ) (s : ℂ) := s * (κ + (s - 1) * remainder w κ s)

variable {w : ℕ → ℝ} {κ δ C : ℝ}

theorem regular_bound (hk : 0 < κ) (hd : 0 < δ) (hd1 : δ < 1) (hc : 0 < C)
    (err : ErrorBound w κ δ C) {s : ℂ} (lo : 1 - δ/2 ≤ s.re) (hi : s.re ≤ 3) :
    ‖regular w κ s‖ ≤ (κ + 2*C/δ) * (|s.im|+3)^2 := by
  have h : ‖s‖ ≤ |s.im|+3 := by
    refine (Complex.norm_le_abs_re_add_abs_im s).trans ?_
    rw [abs_of_nonneg (by linarith : 0 ≤ s.re)]
    linarith
  have hs : ‖s - 1‖ ≤ |s.im| + 3 := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    rw [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, sub_zero]
    linarith [(abs_le.mpr (by constructor <;> linarith) : |s.re - 1| ≤ 3)]
  rw [regular, norm_mul]
  refine (mul_le_mul h (norm_add_le _ _) (norm_nonneg _) (by positivity)).trans ?_
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hk.le]
  have prod := mul_le_mul hs (remainder_bound hd hc err lo) (norm_nonneg _) (by positivity)
  calc
    _ ≤ (|s.im| + 3) * ((|s.im| + 3) * κ + (|s.im| + 3) * (2*C/δ)) :=
      mul_le_mul_of_nonneg_left (add_le_add
        (le_mul_of_one_le_left hk.le (by linarith [abs_nonneg s.im])) prod) (by positivity)
    _ = _ := by ring

theorem continuation (hw : ∀ n, 0 ≤ w n) (hk : 0 < κ) (hd : 0 < δ) (hd1 : δ < 1)
    (hc : 0 < C) (sum : ∀ x : ℝ, 1 ≤ x →
      |(∑ n ∈ Icc 1 ⌊x⌋₊, w n) - κ*x| ≤ C*x^(1-δ)) :
    Nonempty (Continuation w κ δ) := by
  have err : ErrorBound w κ δ C := sum
  refine ⟨regular w κ, ?_, ?_, ?_, ?_, κ + 2*C/δ, by positivity,
    fun _ lo hi => regular_bound hk hd hd1 hc err lo hi⟩
  · exact fun hs => LSeriesSummable_of_sum_norm_bigO_and_nonneg
      (partial_bigO hw hd hc err) hw zero_le_one hs
  · refine DifferentiableOn.analyticOnNhd ?_ (isOpen_lt continuous_const Complex.continuous_re)
    intro s hs
    have diff := remainder_diff hw hd1 hc err (s := s) hs
    unfold regular
    exact (differentiableAt_id.mul (differentiableAt_const _ |>.add
      ((differentiableAt_id.sub (differentiableAt_const _)).mul diff))).differentiableWithinAt
  · simp [regular]
  · intro s hs
    have nz : s - 1 ≠ 0 := sub_ne_zero.mpr fun h => by simp [h] at hs
    rw [regular, series_eq hw hd hc err hs]
    field_simp
    ring

end
end RootSieve.Landau
