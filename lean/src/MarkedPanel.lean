import MarkedExtension
import PanelChoice

namespace RootSieve.Marked
open Real Filter Polynomial
open RootSieve.Signed
open Jacobsthal.Denominator (gain)

variable {f : ℤ[X]} {a A D c : ℝ}

/-- The marking scale uses the original length X, uniformly over the terminal lengths m. -/
theorem panel_extension_for (hf : NoFixedPrime f) (q1 : BandQ1 (fun p => (rootsAt f p).card))
    (ha : 0 < a) (asym : ∀ t : ℝ, 1 ≤ t → |sqSum (ratio f) (exp t) - a*t| ≤ D)
    (hA : 0 < A) (hc : 0 < c) :
    ∀ᶠ X : ℕ in atTop, ∀ m : ℕ, c * log X ^ (0.01 : ℝ) / 2 ≤ log m →
      ∀ p ∈ Panel.first m, ∀ Q : ℕ,
        let Y := Panel.length m p
        let ell := log (log X)
        0.36 * log Y ≤ log Q → log (2 * (Q : ℝ)) < 0.365 * log Y →
        ∃ S, Extension f a A ell Y Q S ∧ 10 ≤ log Y - log Q ∧ gain ell ≤ (log Y - log Q)/10 := by
  have lg : Tendsto (fun X : ℕ => log X) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have ll : Tendsto (fun X : ℕ => log (log X)) atTop atTop := tendsto_log_atTop.comp lg
  have growth := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 0.01)).comp lg
  have decay := (isLittleO_pow_exp_pos_mul_atTop 1
    (by norm_num : (0 : ℝ) < 0.002)).tendsto_div_nhds_zero
  filter_upwards [growth.eventually_ge_atTop (4000 / c), lg.eventually_gt_atTop 0,
    ll.eventually (decay.eventually_le_const (by positivity : 0 < c / 4000)),
    ll.eventually (extension_exists hf q1 ha asym hA), ll.eventually_ge_atTop 1000]
    with X large positive small extend big m high p hp Q
  intro Y ell lower upper
  change 4000 / c ≤ log X ^ (0.01 : ℝ) at large
  have enough : 2000 ≤ log m := by linarith [(div_le_iff₀ hc).mp large]
  have scale : 0.7 * log m ≤ log Y := (Panel.height enough hp).2.2
  change ell ^ 1 / exp (0.002 * ell) ≤ c / 4000 at small
  rw [pow_one, div_le_iff₀ (exp_pos _)] at small
  have identity : exp (0.002 * ell) * exp (0.008 * ell) = log X ^ (0.01 : ℝ) := by
    rw [← exp_add, rpow_def_of_pos positive]
    unfold ell
    congr 1
    ring
  have compare := mul_le_mul_of_nonneg_right small (exp_pos (0.008 * ell)).le
  rw [mul_assoc, identity] at compare
  have tall : 1000 * ell * exp (0.008 * ell) ≤ log Y := by
    linarith only [compare, high, scale, enough]
  have qp : 0 < (Q : ℝ) :=
    zero_lt_one.trans ((log_pos_iff (Nat.cast_nonneg Q)).mp (by linarith))
  rw [log_mul (by norm_num) qp.ne'] at upper
  have qhi : log Q ≤ 0.365 * log Y := by linarith [log_pos (by norm_num : (1 : ℝ) < 2)]
  change 1000 ≤ ell at big
  have huge : 8 * ell ^ 2 ≤ log Y := by nlinarith [add_one_le_exp (0.008 * ell)]
  obtain ⟨S,hS⟩ := extend Y Q tall lower qhi
  exact ⟨S, hS, by linarith, by unfold gain; linarith⟩

theorem panel_extension (hf : NoFixedPrime f) (q1 : BandQ1 (fun p => (rootsAt f p).card))
    (ha : 0 < a) (asym : ∀ t : ℝ, 1 ≤ t → |sqSum (ratio f) (exp t) - a*t| ≤ D)
    (hA : 0 < A) (hc : 0 < c) :
    ∀ᶠ X : ℕ in atTop, ∀ (m : ℕ) (R : Table) (K B : ℝ), c * log X ^ (0.01 : ℝ) / 2 ≤ log m →
      Panel.Choice a K B m R →
      ∃ p ∈ Panel.first m, ∃ x ∈ R p, ∃ Q : ℕ, ∃ colour : (q : ℕ) → ZMod q, ∃ S : Finset ℕ,
        let Y := Panel.length m p
        let T := child R p x
        let P := Panel.labelled T Q
        0.36 * log Y ≤ log Q ∧ log (2 * (Q : ℝ)) < 0.365 * log Y ∧
        (Q : ℝ) / (B * log Q) ≤ P.card ∧ (∀ q ∈ P, colour q ∈ T q) ∧
        (∑ q ∈ P, Panel.error a T Y q (colour q)) ≤ B * P.card * energy a K R m ∧
        Extension f a A (log (log X)) Y Q S ∧ 10 ≤ log Y - log Q ∧
        gain (log (log X)) ≤ (log Y - log Q)/10 := by
  filter_upwards [panel_extension_for hf q1 ha asym hA hc] with X extend m R K B hm choice
  obtain ⟨p,hp,x,hx,Q,col,low,high,count,colok,err⟩ := choice
  obtain ⟨S,rest⟩ := extend m hm p hp Q low high
  exact ⟨p,hp,x,hx,Q,col,S,low,high,count,colok,err,rest⟩

end RootSieve.Marked
