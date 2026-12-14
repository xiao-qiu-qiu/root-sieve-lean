import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace RootSieve
open Real Filter

/-- Choose the saving exponent before taking the large-`k` limit. -/
theorem absorb : ∀ A B : ℝ, 0 < A → 0 < B → ∃ c : ℝ, 0 < c ∧ ∀ᶠ k : ℕ in atTop,
    let L := log k
    let t := log L
    B * (1 + 3 * t + c * t ^ 2) + B / L < A * t ^ 2 := by
  intro A B ha hb
  let c := A / (2 * B)
  have hc : c * (2 * B) = A := div_mul_cancel₀ _ (by positivity)
  refine ⟨c, by unfold c; positivity, ?_⟩
  have hkTop : Tendsto (fun k : ℕ => (k : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hLTop := tendsto_log_atTop.comp hkTop
  have htTop := tendsto_log_atTop.comp hLTop
  filter_upwards [hLTop.eventually (eventually_ge_atTop 1),
    htTop.eventually (eventually_ge_atTop 1),
    htTop.eventually (eventually_gt_atTop (10 * B / A))] with k hL ht hlarge
  intro L t
  change 1 ≤ L at hL
  change 1 ≤ t at ht
  have ht0 : 0 < t := zero_lt_one.trans_le ht
  have hlin : 10 * B < t * A := (div_lt_iff₀ ha).mp hlarge
  linarith only [div_le_self hb.le hL, mul_le_mul_of_nonneg_left ht hb.le,
    mul_lt_mul_of_pos_right hlin ht0, congrArg (fun x : ℝ => x * t ^ 2) hc]

/-- Transfer the square-root endpoint lower estimate from `log m` to `L`. -/
theorem endpoint_lower {A m L t : ℝ} (ha : 0 < A) (hm : 0 < m) (hl : 2 ≤ L)
    (ht : t = log L) (lo : L ≤ log m) (hi : log m ≤ 3 * L) :
    A / 9 * t ^ 2 * (m / L ^ 2) ≤ A * m * log (log m) ^ 2 / log m ^ 2 := by
  have hL : 0 < L := by linarith only [hl]
  have hlog : 0 < log m := hL.trans_le lo
  have ht0 : 0 ≤ t := ht.symm ▸ log_nonneg (by linarith only [hl] : 1 ≤ L)
  have htle : t ≤ log (log m) := ht.trans_le (log_le_log hL lo)
  calc
    _ = A * m * t ^ 2 / (3 * L) ^ 2 := by ring
    _ ≤ _ := by gcongr

end RootSieve
