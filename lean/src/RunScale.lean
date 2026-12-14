import FirstReturn
import ReturnSize
import JacobsthalReturn

namespace RootSieve.Signed
open Real Filter Polynomial

noncomputable def cut (c U : ℝ) (X : ℕ) : ℝ :=
  c * (1 + log (log X / U)) ^ (-0.98 : ℝ) * log X

private theorem bottom_le_cut {c U : ℝ} {X : ℕ} (cp : 0 < c) (hu : exp 1 ≤ U)
    (large : 1 / (1000 * c) ≤ (log U) ^ (0.02 : ℝ)) (active : 2 * U < log X) :
    bottom (log X) ≤ cut c U X := by
  have up := (exp_pos _).trans_le hu
  have lx : U ≤ log X := by linarith
  have xp := up.trans_le lx
  have lu := (le_log_iff_exp_le up).mpr hu
  have ll := log_le_log up lx
  have lp : 0 < log (log X) := by linarith
  let t := 1 + log (log X / U)
  have tp : 0 < t := by unfold t; rw [log_div xp.ne' up.ne']; linarith
  have tl : t ≤ log (log X) := by unfold t; rw [log_div xp.ne' up.ne']; linarith
  have he := large.trans (rpow_le_rpow (by linarith) ll (by norm_num))
  have pow : t ^ (0.98 : ℝ) ≤ 1000 * c * log (log X) := by
    refine (rpow_le_rpow tp.le tl (by norm_num : (0 : ℝ) ≤ 0.98)).trans ?_
    have bound := mul_le_mul_of_nonneg_left ((div_le_iff₀ (by positivity)).mp he)
      (rpow_nonneg lp.le (0.98 : ℝ))
    rw [mul_one, ← mul_assoc, ← rpow_add lp, show (0.98 : ℝ) + 0.02 = 1 by norm_num,
      rpow_one, mul_comm] at bound
    exact bound
  change log X / (1000 * log (log X)) ≤ c * t ^ (-0.98 : ℝ) * log X
  rw [Real.rpow_neg tp.le]
  field_simp
  linarith only [pow]

theorem schedule {f : ℤ[X]} {a K C : ℝ} (hc : 0 < C)
    (pos : ∀ᶠ X : ℕ in atTop, ∀ R : Table, Full f R → 1 ≤ energy a K R X)
    (q8 : ∀ᶠ X : ℕ in atTop, ∀ (R : Table) (b : ℝ), Full f R → bottom (log X) ≤ b →
      b ≤ log X / 3 → Node.Estimates a K C b X R) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1/10 ∧ ∀ᶠ U : ℝ in atTop, 1 ≤ c*U/2 ∧
      ∀ X : ℕ, c*U/2 ≤ log X → ∀ R : Table, Full f R → 1 ≤ energy a K R X ∧
        (2*U < log X → 16 ≤ cut c U X ∧ c*U ≤ cut c U X ∧ cut c U X ≤ log X/3 ∧
          Node.Estimates a K C (cut c U X) X R ∧
          Jacobsthal.Return.Schedule.loss C c (log X/U) ≤ 1/2 ∧
          C * (cut c U X / log X) ^ (1.04 : ℝ) = Jacobsthal.Return.Schedule.loss C c (log X/U)) := by
  let c := min (1/10) (1/(2*C))
  have cp : 0 < c := by unfold c; positivity
  have small : c ≤ 1/10 := min_le_left _ _
  have cost : C * c ≤ 1/2 := by
    have h : c ≤ 1/(2*C) := min_le_right _ _
    linarith only [(le_div_iff₀ (by positivity)).mp h]
  obtain ⟨N, hN⟩ := eventually_atTop.mp (pos.and q8)
  refine ⟨c, cp, small, ?_⟩
  have growth := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 0.02)).comp tendsto_log_atTop
  filter_upwards [eventually_ge_atTop (exp 1), eventually_ge_atTop ((16 + 2 * (N : ℝ)) / c),
    growth.eventually_ge_atTop (1 / (1000 * c))] with U hu hu' hpow
  have ub := (div_le_iff₀ cp).mp hu'
  have un := Nat.cast_nonneg (α := ℝ) N
  have one : 1 ≤ c * U / 2 := by linarith
  refine ⟨one, ?_⟩
  intro X hx R full
  have xp : 0 < (X : ℝ) := by
    by_contra! bad
    rw [le_antisymm bad (Nat.cast_nonneg _), log_zero] at hx
    linarith
  have xn : N ≤ X := Nat.cast_le.mp (by linarith [log_le_sub_one_of_pos xp] : (N : ℝ) ≤ X)
  refine ⟨(hN X xn).1 R full, ?_⟩
  intro active
  have up := (exp_pos _).trans_le hu
  have lpos : 0 < log X := by linarith
  have scale : 1 ≤ log X / U := (one_le_div up).mpr (by linarith)
  let t := 1 + log (log X / U)
  have t1 : 1 ≤ t := le_add_of_nonneg_right (log_nonneg scale)
  have tp := zero_lt_one.trans_le t1
  have ts : t ^ (0.98 : ℝ) ≤ log X / U := by
    refine (rpow_le_rpow_of_exponent_le t1 (by norm_num : (0.98 : ℝ) ≤ 1)).trans ?_
    rw [rpow_one]
    unfold t
    linarith only [log_le_sub_one_of_pos (zero_lt_one.trans_le scale)]
  have low : c * U ≤ cut c U X := by
    change c * U ≤ c * t ^ (-0.98 : ℝ) * log X
    rw [Real.rpow_neg tp.le]
    field_simp
    linarith only [(le_div_iff₀ up).mp ts]
  have coeff : c * t ^ (-0.98 : ℝ) ≤ c :=
    mul_le_of_le_one_right cp.le (rpow_le_one_of_one_le_of_nonpos t1 (by norm_num))
  have high : cut c U X ≤ log X / 3 := by
    change c * t ^ (-0.98 : ℝ) * log X ≤ _
    linarith only [mul_le_mul_of_nonneg_right (coeff.trans small) lpos.le, lpos]
  refine ⟨by linarith, low, high, (hN X xn).2 R _ full (bottom_le_cut cp hu hpow active) high,
    ?_, ?_⟩
  · refine le_trans (mul_le_mul_of_nonneg_left ?_ hc.le) cost
    exact (rpow_le_self_of_le_one (by positivity) (coeff.trans (by linarith)) (by norm_num)).trans coeff
  · rw [cut, mul_div_cancel_right₀ _ lpos.ne']
    rfl

end RootSieve.Signed
