import BottomEstimate
import H2ANT.PrimeDistribution.Chebyshev

namespace RootSieve
open Real Filter Finset Polynomial H2ANT.PrimeDistribution
open scoped Topology

noncomputable def ordinary (p : ℕ) : ℝ := if p.Prime then 1 / ((p : ℝ) - 1) else 0

theorem ordinary_nonneg (p : ℕ) : 0 ≤ ordinary p := by
  unfold ordinary
  split
  · rename_i hp
    exact div_nonneg zero_le_one (sub_nonneg.mpr (by exact_mod_cast hp.one_le))
  · exact le_rfl

private theorem factor_log {p n : ℕ} (hn : n < p) :
    log (1 + (n : ℝ) / ((p : ℝ) - n)) = -log (1 - (n : ℝ) / p) := by
  have hp : 0 < (p : ℝ) := by exact_mod_cast (show 0 < p by omega)
  have diff : 0 < (p : ℝ) - n := sub_pos.mpr (by exact_mod_cast hn)
  rw [← log_inv, show 1 - (n : ℝ) / p = ((p : ℝ) - n) / p by field_simp, inv_div]
  congr 1
  field_simp
  ring

theorem mertens_ratio {f : ℤ[X]} (hf : NoFixedPrime f) {V : ℝ} (hv : 0 < V)
    (hlim : ∀ N : ℕ, ∀ᶠ t : ℝ in atTop, |t * Signed.productBelow f t - V| ≤ 1 / t ^ N) :
    Tendsto (fun N : ℕ => ∑ p ∈ Nat.primesBelow N,
      (log (1 + ratio f p) - log (1 + ordinary p))) atTop
        (𝓝 (-eulerMascheroniConstant - log V)) := by
  have prodlim : Tendsto (fun t : ℝ => t * Signed.productBelow f t) atTop (𝓝 V) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _ ) ?_
      (tendsto_const_nhds.div_atTop tendsto_id : Tendsto (fun t : ℝ => 1/t) atTop (𝓝 0))
    simpa only [norm_eq_abs, pow_one] using hlim 1
  let x (N : ℕ) : ℝ := N - 1/2
  have xt : Tendsto x atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (b + 1/2)] with n hn
    exact le_sub_iff_add_le.mpr hn
  have lt := tendsto_log_atTop.comp xt
  have err : Tendsto (fun N : ℕ => log (∏ p ∈ Nat.primesLE ⌊x N⌋₊, (1 - (p : ℝ)⁻¹)) -
      (-log (log (x N)) - eulerMascheroniConstant)) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ (tendsto_const_nhds.div_atTop lt :
      Tendsto (fun N => (2 * mertensOneBound + 1) / log (x N)) atTop (𝓝 0))
    filter_upwards [xt.eventually_ge_atTop 2] with N hx
    rw [Real.norm_eq_abs]
    exact abs_log_mertens_three_sub_le hx
  have lim := (err.sub (prodlim.comp lt |>.log hv.ne')).sub_const eulerMascheroniConstant
  rw [show 0 - log V - eulerMascheroniConstant = -eulerMascheroniConstant - log V by ring] at lim
  apply lim.congr'
  filter_upwards [xt.eventually_ge_atTop 2] with N hx
  have xp : 1 < x N := by linarith
  have ce : ⌈x N⌉₊ = N := by
    apply eq_of_forall_ge_iff
    intro k
    rw [Nat.ceil_le]
    unfold x
    constructor
    · intro h
      by_contra! bad
      have le : (k : ℝ) + 1 ≤ N := by exact_mod_cast bad
      linarith
    · intro h
      linarith [(Nat.cast_le.mpr h : (N : ℝ) ≤ k)]
  have pe : Nat.primesLE ⌊x N⌋₊ = Nat.primesBelow N := by
    ext p
    rw [Nat.mem_primesLE, Nat.mem_primesBelow, Nat.le_floor_iff (zero_lt_one.trans xp).le]
    refine and_congr_left fun _ => ⟨fun h => ?_, fun h => ?_⟩
    · exact Nat.cast_lt (α := ℝ) |>.mp (by unfold x at h; linarith)
    · have le : (p : ℝ) + 1 ≤ N := by exact_mod_cast h
      unfold x
      linarith
  have nn (p : ℕ) (h : p ∈ Nat.primesBelow N) : 0 < 1 - Signed.density f p := by
    have pr := Nat.prime_of_mem_primesBelow h
    exact sub_pos.mpr ((div_lt_one (by exact_mod_cast pr.pos : 0 < (p : ℝ))).mpr
      (by exact_mod_cast (local_bounds hf pr).2))
  have one (p : ℕ) (h : p ∈ Nat.primesBelow N) : 1 - (p : ℝ)⁻¹ ≠ 0 :=
    (sub_pos.mpr (inv_lt_one_of_one_lt₀ (by exact_mod_cast (Nat.prime_of_mem_primesBelow h).one_lt : (1 : ℝ) < p))).ne'
  simp only [Function.comp_apply, Signed.productBelow, exp_log (zero_lt_one.trans xp), ce, pe]
  rw [log_mul (log_pos xp).ne' (prod_pos nn).ne', log_prod (fun p h => (nn p h).ne'),
    log_prod one]
  rw [show ∀ a b c d : ℝ, a - (-b - c) - (b + d) - c = a - d from by intros; ring,
    ← sum_sub_distrib]
  apply sum_congr rfl
  intro p hp
  have pr := Nat.prime_of_mem_primesBelow hp
  have e := factor_log pr.one_lt
  simp only [Nat.cast_one, one_div] at e
  rw [ordinary, ite_eq_left pr, one_div, e, ratio, factor_log (local_bounds hf pr).2, Signed.density]
  ring

end RootSieve
