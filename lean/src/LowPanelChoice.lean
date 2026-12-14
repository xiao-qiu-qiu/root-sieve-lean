import MarkedPanel
import CostTruncate
import Panel

noncomputable section
namespace RootSieve.Signed.Panel
open Real Filter Polynomial
open Square (cutCost)
open scoped Classical

def chosen (f : ℤ[X]) (a ell : ℝ) (Y Q : ℕ) : Finset ℕ :=
  if h : ∃ S, Marked.Extension f a (cutCost f) ell Y Q S then h.choose else ∅

theorem chosen_spec {f : ℤ[X]} {a ell : ℝ} {Y Q : ℕ}
    (h : ∃ S, Marked.Extension f a (cutCost f) ell Y Q S) :
    Marked.Extension f a (cutCost f) ell Y Q (chosen f a ell Y Q) := by
  rw [chosen, dite_eq_left h]
  exact h.choose_spec

theorem terminal_late {c : ℝ} (hc : 0 < c) {P : ℕ → Prop} (late : ∀ᶠ m in atTop, P m) :
    ∀ᶠ X : ℕ in atTop, ∀ m : ℕ, c * log X ^ (0.01 : ℝ) / 2 ≤ log m → P m := by
  obtain ⟨N, bound⟩ := eventually_atTop.mp late
  have grow : Tendsto (fun X : ℕ => log X ^ (0.01 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 0.01)).comp
      (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [grow.eventually_ge_atTop (2 * N / c)] with X tall m high
  apply bound
  exact Nat.cast_le.mp (show (N : ℝ) ≤ m by
    linarith only [high, (div_le_iff₀ hc).mp tall, log_le_self (Nat.cast_nonneg m)])

theorem panel_scale {c B : ℝ} (hc : 0 < c) (hb : 0 < B) :
    ∀ᶠ X : ℕ in atTop, ∀ m : ℕ, c * log X ^ (0.01 : ℝ) / 2 ≤ log m →
      log m ≤ 2 * log X ^ (0.01 : ℝ) → ∀ p ∈ first m, ∀ (Q : ℕ) (P : Finset ℕ),
        let Y := length m p
        let ell := log (log X)
        0.36 * log Y ≤ log Q → log (2 * (Q : ℝ)) < 0.365 * log Y →
        (Q : ℝ) / (B * log Q) ≤ P.card →
        0 < Y ∧ 0 < Q ∧ P.Nonempty ∧ ell^2 ≤ log Q ∧
        (Q : ℝ) ≤ exp (2*ell) * P.card ∧ log Q ≤ exp ell := by
  have lg : Tendsto (fun X : ℕ => log X) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have ll : Tendsto (fun X : ℕ => log (log X)) atTop atTop := tendsto_log_atTop.comp lg
  have slow := (isLittleO_pow_exp_pos_mul_atTop 2
    (by norm_num : (0 : ℝ) < 0.01)).tendsto_div_nhds_zero
  filter_upwards [terminal_late hc (lg.eventually_ge_atTop 2000),
    ll.eventually (slow.eventually_le_const (by positivity : 0 < c / 10)),
    lg.eventually_ge_atTop 1, lg.eventually_ge_atTop B]
    with X large small xp late m base cap p hp Q P
  intro Y ell lo hi many
  have high := large m base
  have up : log Y ≤ log m := (height high hp).1.trans (sub_le_self _ (log_natCast_nonneg p))
  have down : 0.7 * log m ≤ log Y := (height high hp).2.2
  have yp : 0 < (Y : ℝ) :=
    zero_lt_one.trans ((log_pos_iff (Nat.cast_nonneg Y)).mp (by linarith))
  have lq : 0 < log Q := by linarith
  have qp : 0 < (Q : ℝ) := zero_lt_one.trans ((log_pos_iff (Nat.cast_nonneg Q)).mp lq)
  rw [log_mul (by norm_num) qp.ne'] at hi
  have expell : exp ell = log X := exp_log (zero_lt_one.trans_le xp)
  have top : log Q ≤ exp ell := by
    have bound := rpow_le_rpow_of_exponent_le xp (by norm_num : (0.01 : ℝ) ≤ 1)
    rw [rpow_one] at bound
    rw [expell]
    linarith only [bound, hi, cap, up, xp, log_nonneg (by norm_num : (1 : ℝ) ≤ 2)]
  have pl : 0 < (P.card : ℝ) := (div_pos qp (mul_pos hb lq)).trans_le many
  refine ⟨Nat.cast_pos.mp yp, Nat.cast_pos.mp qp, Finset.card_pos.mp (Nat.cast_pos.mp pl),
    ?_, ?_, top⟩
  · change ell^2 / exp (0.01 * ell) ≤ c / 10 at small
    rw [div_le_iff₀ (exp_pos _), mul_comm (0.01 : ℝ),
      ← rpow_def_of_pos (zero_lt_one.trans_le xp)] at small
    linarith only [small, base, lo, down, high]
  · have factor : B * log Q ≤ exp (2*ell) := by
      rw [two_mul, exp_add]
      exact mul_le_mul (late.trans_eq expell.symm) top lq.le (exp_pos _).le
    exact ((div_le_iff₀ (mul_pos hb lq)).mp many).trans
      ((mul_le_mul_of_nonneg_left factor pl.le).trans_eq (mul_comm _ _))

end RootSieve.Signed.Panel
