import Capture

namespace RootSieve.Signed.Window
open Real Filter Polynomial

theorem gain_of_capture {f : ℤ[X]} (hf : NoFixedPrime f)
    (q1 : BandQ1 (fun p => (rootsAt f p).card)) (dense : DenseChoices f)
    {a K C c : ℝ} (ctrl : ∀ᶠ U : ℝ in atTop, Control f a K C c U)
    (capture : Capture f a K c) : CubeGain f a := by
  obtain ⟨ρ, hp, test⟩ := colour_test hf q1 dense C c
  obtain ⟨η, he, lists⟩ := capture (ρ / 2) (by positivity)
  let F := exp (2 * Jacobsthal.Return.Schedule.total C c)
  have fp : 0 < F := exp_pos _
  let A := η * ρ / (4 * F)
  have ap : 0 < A := by unfold A; positivity
  have lg : Tendsto (fun X : ℕ => log (log X)) atTop atTop :=
    tendsto_log_atTop.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have grow := (tendsto_pow_atTop (by decide : (2 : ℕ) ≠ 0)).comp lg
  refine ⟨A, ap, ?_⟩
  filter_upwards [test, lists, terminal_growth.eventually ctrl, active_eventually,
    grow.eventually_ge_atTop ((K+1)/A)] with X miss cover control act large R full
  obtain ⟨S, cand, small⟩ := cover R full
  have lb := miss _ _ _ R S control full act cand
  let l := run (cut c (terminalScale X)) (terminalScale X) X R
  have fit : c * terminalScale X / 2 ≤ log X := by
    linarith only [mul_le_mul_of_nonneg_right control.small control.up.le, act, control.up]
  have valid (t : Window) (ht : t ∈ l) := terminal control.scale full fit ht
  have ep := control.one X fit R full
  have upper : sum l (value a K) ≤ F * energy a K R X :=
    (control.mean full fit).2.trans (mul_le_mul_of_nonneg_right
      (exp_le_exp.mpr (mul_le_mul_of_nonneg_left (control.room_le X) (by norm_num)))
      (zero_le_one.trans ep))
  have main : η * log (log X) ^ 2 * (ρ / 2) ≤ F * energy a K R X := by
    refine le_trans ?_ ((residual_bound (S := S) (η := η) (X := X) (l := l) (a := a) (K := K)
      (fun t ht => (valid t ht).positive.le)
      (fun t ht => zero_le_one.trans (control.one _ (valid t ht).lower _ (valid t ht).full))).trans upper)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    unfold l
    linarith only [lb, small]
  have lower : 2 * A * log (log X) ^ 2 ≤ energy a K R X := by
    apply le_of_mul_le_mul_left _ fp
    apply le_trans _ main
    apply le_of_eq
    unfold A
    field_simp
    norm_num
  have cost : K + 1 ≤ log (log X) ^ 2 * A := (div_le_iff₀ ap).mp large
  unfold energy at lower
  linarith only [lower, cost]

theorem saving_of_capture {f : ℤ[X]} (hf : NoFixedPrime f)
    (q1 : BandQ1 (fun p => (rootsAt f p).card)) (dense : DenseChoices f)
    (lists : ∀ a D K C c : ℝ, 0 < a → 0 < K → 0 < C → 0 < c → c ≤ 1/10 →
      (∀ t : ℝ, 1 ≤ t → |sqSum (ratio f) (exp t) - a * t| ≤ D) →
      (∀ᶠ U : ℝ in atTop, Control f a K C c U) → Capture f a K c) : Saving f := by
  obtain ⟨a, D, ha, asym⟩ := linear_denominator hf (band_theta q1)
  obtain ⟨K, C, c, hk, hc, cp, small, ctrl⟩ := controls hf q1 ha asym
  exact saving_of_cube hf q1 ha asym (gain_of_capture hf q1 dense ctrl
    (lists a D K C c ha hk hc cp small asym ctrl))

end RootSieve.Signed.Window
