import ReturnBalanceBounds

namespace RootSieve.Signed
open Finset Real Filter Polynomial
open Jacobsthal.Signed.Boundary

private theorem row_approx (R : Table) (i : Bool) {h b v T K : ℝ}
    (smooth : Jacobsthal.Signed.Smooth Linear.profile balance K) (hk : 0 < K)
    (ht : 1 ≤ T) (hh : 32 ≤ h) (hb : 1 ≤ b)
    (vh : (if i then 3 else 2 : ℝ) * v ≤ h)
    (mass : ∑ p ∈ band b v, (R p).card * weight h p ≤ 8*h) :
    |(∑ p ∈ band b v, (R p).card * (weight h p * balanceDiff T (!i) (h - log p) (log p))) -
      (∑ p ∈ band b v, (R p).card * (weight h p * balance (!i) ((h - log p)/log p)))| ≤
      8*h * (10*K / T) := by
  have tp := zero_lt_one.trans_le ht
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_
    (mul_le_mul_of_nonneg_right mass (by positivity : 0 ≤ 10*K / T)))
  rw [sum_mul]
  apply sum_le_sum
  intro p hm
  obtain ⟨_, lo, hi⟩ := mem_band.mp hm
  have margin : 2 * v ≤ h := by split at vh <;> linarith
  have odd (hi' : (!i) = false) : 2 * log p ≤ h - log p := by
    cases i
    · simp at hi'
    · simp only [ite_true] at vh
      linarith
  have approx := balance_approx smooth hk ht (by linarith : 16 ≤ h - log p)
    (hb.trans lo) (by linarith) (!i) odd
  have nn : 0 ≤ weight h p := by unfold weight; positivity
  rw [← mul_sub, ← mul_sub, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _),
    abs_of_nonneg nn, mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left approx nn) (Nat.cast_nonneg _)

private theorem main_difference {h T a b : ℝ} (hp : 0 < h) (tp : 0 < T)
    (ha : |a| ≤ 1 / T^2) (hb : |b| ≤ 1 / T^2) :
    |(T*h^2/2) * (a/h^2 - b/(h + 1/T)^2)| ≤ 1 / T := by
  have low := le_add_of_nonneg_right (by positivity : 0 ≤ 1/T) (a := h)
  rw [abs_mul, abs_of_pos (by positivity : 0 < T*h^2/2)]
  refine (mul_le_mul_of_nonneg_left (abs_sub _ _) (by positivity : 0 ≤ T*h^2/2)).trans ?_
  rw [abs_div, abs_div, abs_of_nonneg (sq_nonneg h), abs_of_nonneg (sq_nonneg (h + 1/T))]
  have first := div_le_div_of_nonneg_right ha (sq_nonneg h)
  have second := (div_le_div_of_nonneg_right hb (sq_nonneg (h + 1/T))).trans
    (div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hp) (pow_le_pow_left₀ hp.le low 2))
  refine (mul_le_mul_of_nonneg_left (add_le_add first second) (by positivity :
    0 ≤ T*h^2/2)).trans_eq ?_
  field_simp
  ring

/-- Mass balance on a full row. The finite-difference step is h^(-1012). -/
theorem balance_row {f : ℤ[X]} (hf : NoFixedPrime f)
    (q1 : BandQ1 (fun p => (rootsAt f p).card)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ h : ℝ in atTop, ∀ (R : Table) (i : Bool) (b v : ℝ), Full f R →
      bottom h ≤ b → b ≤ v → (if i then 3 else 2 : ℝ) * v ≤ h →
      |balance i (h/v) - (∑ p ∈ band b v, (R p).card *
        (weight h p * balance (!i) ((h-log p)/log p)))| ≤ C * exp (-1.01 * (h/b)) := by
  obtain ⟨K, hk, smooth⟩ := balance_smooth
  refine ⟨101*K + 1, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (32 : ℝ), bottom_square, balance_mass_bound hf q1,
    balance_main_bound hf q1 2024] with h hh bottom mass err R i b v full lo bv vh
  have h1 : 1 ≤ h := by linarith
  have hp := zero_lt_one.trans_le h1
  have bp := bottom.1.trans_le lo
  have b1 : 1 ≤ b := by nlinarith [bottom.2, bottom.1]
  have vp := bp.trans_le bv
  have margin : 2 * v ≤ h := by split at vh <;> linarith
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = h^1012 := ⟨_, rfl⟩
  have ht : 1 ≤ T := by rw [hT]; exact one_le_pow₀ h1
  have tp := zero_lt_one.trans_le ht
  have rate : h / T ≤ exp (-1.01 * (h / b)) := by
    refine le_trans ?_ (balance_rate hp bottom.1 lo)
    rw [div_le_div_iff₀ tp (by positivity), one_mul, ← pow_succ', hT]
    exact pow_le_pow_right₀ h1 (by decide : 1011 ≤ 1012)
  have rate' : 1 / T ≤ exp (-1.01 * (h / b)) :=
    (div_le_div_of_nonneg_right h1 tp.le).trans rate
  have first := balance_approx smooth hk ht (by linarith : 16 ≤ h) (b1.trans bv)
    (by linarith) i (fun _ => margin)
  have last := balance_approx smooth hk ht (by linarith : 16 ≤ h) b1
    (by linarith) i (fun _ => by linarith)
  have tail := smooth.tail i (h/b) ((le_div_iff₀ bp).mpr (by linarith))
  have row := row_approx R i smooth hk ht hh b1 vh (mass R b v full lo bv margin)
  have near : h + 1/T ≤ 2*h := by linarith [(div_le_one tp).mpr ht]
  have e := err R i b v h full lo bv margin le_rfl (by linarith)
  have e' := err R i b v (h + 1/T) full lo bv margin (le_add_of_nonneg_right (by positivity)) near
  rw [show h^2024 = T^2 by rw [hT, ← pow_mul]] at e e'
  have diff := main_difference hp tp e e'
  have eq := balance_diff_transfer R i tp bp bv margin
  have cost := mul_le_mul_of_nonneg_left rate' hk.le
  have total := mul_le_mul_of_nonneg_left rate hk.le
  rw [abs_le] at first last tail row diff ⊢
  simp only [div_eq_mul_inv] at first last tail row diff eq cost total rate' ⊢
  constructor <;> linarith only [first, last, tail, row, diff, eq, cost, total, rate',
    mul_nonneg hk.le (exp_pos (-1.01 * (h * b⁻¹))).le]

end RootSieve.Signed
