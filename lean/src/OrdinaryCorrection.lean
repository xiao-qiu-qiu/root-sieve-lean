import MertensRatio
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.PSeries

namespace RootSieve
open Finset Filter Real
open scoped Topology

private theorem ordinary_factor {p : ℕ} (hp : p.Prime) (x : ℝ) :
    (1 + ordinary p * x) * (1 - x / p) = 1 + x * (1 - x) / (p * ((p : ℝ) - 1)) := by
  have hp1 : 1 < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hp0 := zero_lt_one.trans hp1
  have hd := sub_pos.mpr hp1
  rw [ordinary, ite_eq_left hp]
  field_simp
  ring

private theorem ordinary_bound {p : ℕ} (hp : p.Prime) {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) :
    ‖log ((1 + ordinary p * x) * (1 - x / p))‖ ≤ 2 * (1 / (p : ℝ) ^ 2) := by
  have hp2 : 2 ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hp0 : 0 < (p : ℝ) := by linarith
  have hd : 0 < (p : ℝ) - 1 := by linarith
  have lower := mul_nonneg hx (sub_nonneg.mpr hx1)
  have upper : x * (1 - x) ≤ 1 := (mul_le_of_le_one_right hx (sub_le_self _ hx)).trans hx1
  rw [ordinary_factor hp, Real.norm_eq_abs, abs_of_nonneg (log_nonneg (by
    exact le_add_of_nonneg_right (div_nonneg lower (by positivity))))]
  refine (log_le_sub_one_of_pos (by positivity)).trans ?_
  rw [add_sub_cancel_left, ← mul_div_assoc, mul_one, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [mul_le_mul_of_nonneg_right upper (sq_nonneg (p : ℝ)),
    mul_le_mul_of_nonneg_left hp2 hp0.le]

theorem ordinary_correction : ∃ G : ℝ → ℝ,
    (∀ s : ℝ, 0 < s → Tendsto (fun N : ℕ => ∑ p ∈ Nat.primesBelow N,
      log ((1 + ordinary p * exp (-s * log p)) * (1 - exp (-s * log p) / (p : ℝ))))
      atTop (𝓝 (G s))) ∧ Tendsto G (𝓝[>] 0) (𝓝 0) := by
  let f (s : ℝ) (p : ℕ) := if p.Prime then
    log ((1 + ordinary p * exp (-s * log p)) * (1 - exp (-s * log p) / (p : ℝ))) else 0
  have major := (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).mul_left 2
  have bound (s : ℝ) (hs : 0 < s) (p : ℕ) : ‖f s p‖ ≤ 2 * (1 / (p : ℝ) ^ 2) := by
    by_cases hp : p.Prime
    · simp only [f, hp, ite_true]
      exact ordinary_bound hp (exp_pos _).le (exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs.le) (log_natCast_nonneg p)))
    · simp only [f, hp, ite_false, norm_zero]
      positivity
  refine ⟨fun s => ∑' p, f s p, ?_, ?_⟩
  · intro s hs
    simp only [Nat.primesBelow_eq_filter_range, sum_filter]
    exact (Summable.of_norm_bounded major (bound s hs)).hasSum.tendsto_sum_nat
  · have point (p : ℕ) : Tendsto (fun s => f s p) (𝓝[>] 0) (𝓝 0) := by
      by_cases hp : p.Prime
      · have lim : Tendsto (fun s : ℝ => exp (-s * log p)) (𝓝[>] 0) (𝓝 1) := by
          have ht : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
          simpa [Function.comp_def] using
            (Real.continuous_exp.tendsto _).comp (ht.neg.mul_const (log p))
        have arg := ((lim.mul (lim.const_sub 1)).div_const
          (p * ((p : ℝ) - 1))).const_add 1
        simp only [sub_self, mul_zero, zero_div, add_zero] at arg
        simpa only [f, hp, ite_true, ordinary_factor hp, log_one] using arg.log one_ne_zero
      · simpa only [f, hp, ite_false] using
          (tendsto_const_nhds : Tendsto (fun _ : ℝ => (0 : ℝ)) (𝓝[>] 0) (𝓝 0))
    simpa only [tsum_zero] using tendsto_tsum_of_dominated_convergence
      (f := f) (g := fun _ => 0) major point (eventually_mem_nhdsWithin.mono fun s hs => bound s hs)

end RootSieve
