import BandMass

namespace RootSieve
open Finset Filter Real
open scoped Topology

private theorem log_loss {z : ℝ} (hz : z ≤ 1 / 2) : |log (1 - z) + z| ≤ 2 * z ^ 2 := by
  have hp : 0 < 1 - z := by linarith
  have lo := one_sub_inv_le_log_of_pos hp
  have hi := log_le_sub_one_of_pos hp
  have aux : (1 - z)⁻¹ ≤ 1 + z + 2 * z ^ 2 := by
    rw [inv_le_iff_one_le_mul₀ hp]
    nlinarith only [mul_nonneg (sq_nonneg z) (show 0 ≤ 1 - 2 * z by linarith)]
  rw [abs_le]
  constructor <;> linarith [sq_nonneg z]

private noncomputable def productLog (ν : ℕ → ℕ) (t : ℝ) :=
  log t + ∑ p ∈ Nat.primesBelow ⌈exp t⌉₊, log (1 - (ν p : ℝ) / p)

private theorem productLog_difference (ν : ℕ → ℕ) {u v : ℝ} (huv : u ≤ v) :
    productLog ν v - productLog ν u = (log v - log u) +
      ∑ p ∈ Nat.primesLE ⌊exp v⌋₊ with exp u ≤ (p : ℕ) ∧ (p : ℝ) < exp v,
        log (1 - (ν p : ℝ) / p) := by
  have sub : Nat.primesBelow ⌈exp u⌉₊ ⊆ Nat.primesBelow ⌈exp v⌉₊ := by
    intro p hp
    rw [Nat.mem_primesBelow] at hp ⊢
    exact ⟨hp.1.trans_le (Nat.ceil_mono (exp_le_exp.mpr huv)), hp.2⟩
  have diff : Nat.primesBelow ⌈exp v⌉₊ \ Nat.primesBelow ⌈exp u⌉₊ =
      (Nat.primesLE ⌊exp v⌋₊).filter (fun p : ℕ => exp u ≤ (p : ℝ) ∧ (p : ℝ) < exp v) := by
    ext p
    rw [Finset.mem_sdiff, Nat.mem_primesBelow, Nat.mem_primesBelow, Nat.lt_ceil,
      Nat.lt_ceil, mem_filter, Nat.mem_primesLE]
    exact ⟨fun h => ⟨⟨Nat.le_floor h.1.1.le, h.1.2⟩,
      le_of_not_gt (fun hlt => h.2 ⟨hlt, h.1.2⟩), h.1.1⟩,
      fun h => ⟨⟨h.2.2, h.1.2⟩, fun hlt => h.2.1.not_gt hlt.1⟩⟩
  rw [productLog, productLog, add_sub_add_comm, ← sum_sdiff_eq_sub sub, diff]

private theorem productLog_bound (ν : ℕ → ℕ) (B : ℕ) (hν : ∀ p : ℕ, p.Prime → ν p ≤ B)
    (h : BandQ1 ν) (N : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ᶠ u : ℝ in atTop, ∀ v ≥ u,
      |productLog ν v - productLog ν u| ≤ C / u ^ N := by
  obtain ⟨C, hc, mass⟩ := band_mass ν B hν h N
  obtain ⟨D, hd, weighted⟩ := weighted_band_mass ν B hν h 0
  obtain ⟨t₀, decay⟩ := eventually_atTop.mp
    ((isLittleO_pow_exp_pos_mul_atTop (N + 1) zero_lt_one).bound one_pos)
  refine ⟨2 * B * (D + 1) + C, by positivity, ?_⟩
  filter_upwards [mass, weighted, eventually_ge_atTop t₀, eventually_ge_atTop (1 : ℝ),
    tendsto_exp_atTop.eventually_ge_atTop (2 * B)] with u hm hw hu hu1 hb v huv
  have hu0 := zero_lt_one.trans_le hu1
  let P := (Nat.primesLE ⌊exp v⌋₊).filter (fun p : ℕ => exp u ≤ (p : ℝ) ∧ (p : ℝ) < exp v)
  let w (p : ℕ) := (ν p : ℝ) / p
  have small : ∑ p ∈ P, w p / log p ≤ D + 1 := by
    have e := (abs_le.mp (hw v huv)).2
    rw [pow_zero, div_one] at e
    have h1 := (div_le_one hu0).mpr hu1
    have hv := one_div_nonneg.mpr (hu0.le.trans huv)
    unfold P w
    linarith only [e, h1, hv]
  have error : |∑ p ∈ P, (log (1 - w p) + w p)| ≤ (2 * B / u ^ N) * (D + 1) := by
    refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_
      (mul_le_mul_of_nonneg_left small (by positivity : 0 ≤ 2 * (B : ℝ) / u ^ N)))
    rw [mul_sum]
    apply sum_le_sum
    intro p hp
    obtain ⟨hp', hu', _⟩ := mem_filter.mp hp
    have hp0 := (exp_pos _).trans_le hu'
    have hn : (ν p : ℝ) ≤ B := Nat.cast_le.mpr (hν p (Nat.prime_of_mem_primesLE hp'))
    have hl := (le_log_iff_exp_le hp0).mpr hu'
    have hl0 := hu0.trans_le hl
    have hpow := decay (log p) (hu.trans hl)
    simp only [one_mul, exp_log hp0, Real.norm_eq_abs, abs_of_pos hp0,
      abs_of_pos (pow_pos hl0 _)] at hpow
    rw [pow_succ] at hpow
    have factor : w p * log p ≤ B / u ^ N := by
      have le := (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hu0.le hl N) hl0.le).trans hpow
      unfold w
      rw [div_mul_eq_mul_div, div_le_div_iff₀ hp0 (pow_pos hu0 _)]
      rw [mul_assoc, mul_comm (log p)]
      exact mul_le_mul hn le (by positivity) (by positivity)
    have half : w p ≤ 1 / 2 := by
      unfold w
      rw [div_le_div_iff₀ hp0 (by norm_num : (0 : ℝ) < 2)]
      linarith only [hn, hb.trans hu']
    refine (log_loss half).trans ?_
    have hn0 : 0 ≤ w p := by unfold w; positivity
    calc
      _ = 2 * (w p * log p) * (w p / log p) := by field_simp
      _ ≤ 2 * (B / u ^ N) * (w p / log p) := by gcongr
      _ = _ := by ring
  rw [sum_add_distrib] at error
  have e := hm v huv
  rw [productLog_difference ν huv, abs_le, add_div, mul_div_right_comm]
  unfold P w at error
  constructor <;> linarith only [abs_le.mp error, abs_le.mp e]

theorem product_limit (ν : ℕ → ℕ) (B : ℕ) (hν : ∀ p : ℕ, p.Prime → ν p ≤ B ∧ ν p < p)
    (h : BandQ1 ν) : ∃ V : ℝ, 0 < V ∧ ∀ N : ℕ, ∀ᶠ t : ℝ in atTop,
      |t * (∏ p ∈ Nat.primesBelow ⌈exp t⌉₊, (1 - (ν p : ℝ) / p)) - V| ≤ 1 / t ^ N := by
  have bounds := productLog_bound ν B (fun p hp => (hν p hp).1) h
  have cauchy : CauchySeq (productLog ν) := by
    obtain ⟨C, _, e⟩ := bounds 1
    apply Metric.cauchySeq_iff'.mpr
    intro ε hε
    obtain ⟨a, ha, ha0, large⟩ := (e.and ((eventually_gt_atTop (0 : ℝ)).and
      (eventually_gt_atTop (C / ε)))).exists
    refine ⟨a, fun b hb => ?_⟩
    rw [Real.dist_eq]
    refine (ha b hb).trans_lt ?_
    rw [pow_one, div_lt_iff₀ ha0, mul_comm]
    exact (div_lt_iff₀ hε).mp large
  obtain ⟨L, lim⟩ := cauchySeq_tendsto_of_complete cauchy
  refine ⟨exp L, exp_pos _, fun N => ?_⟩
  obtain ⟨C, hc, e⟩ := bounds (N + 1)
  filter_upwards [e, eventually_gt_atTop (0 : ℝ), eventually_ge_atTop (2 * C * exp L),
    (lim.sub_const L).abs.eventually_lt_const (by simp : |L - L| < 1)] with t ht ht0 large small
  have dist : |productLog ν t - L| ≤ C / t ^ (N + 1) := by
    rw [abs_sub_comm]
    apply le_of_tendsto (lim.sub_const (productLog ν t)).abs
    filter_upwards [eventually_ge_atTop t] with v hv using ht v hv
  have eq : exp (productLog ν t) = t * (∏ p ∈ Nat.primesBelow ⌈exp t⌉₊, (1 - (ν p : ℝ) / p)) := by
    rw [productLog, exp_add, exp_log ht0, Real.exp_sum]
    congr 1
    apply prod_congr rfl
    intro p hp
    have prime := (Nat.mem_primesBelow.mp hp).2
    have hp0 : 0 < (p : ℝ) := by exact_mod_cast prime.pos
    exact exp_log (sub_pos.mpr ((div_lt_one hp0).mpr (by exact_mod_cast (hν p prime).2)))
  rw [← eq, show exp (productLog ν t) - exp L = (exp (productLog ν t - L) - 1) * exp L by
    rw [sub_mul, ← exp_add, sub_add_cancel, one_mul], abs_mul, abs_of_pos (exp_pos L)]
  refine (mul_le_mul_of_nonneg_right ((abs_exp_sub_one_le small.le).trans
    (mul_le_mul_of_nonneg_left dist (by norm_num))) (exp_pos L).le).trans ?_
  rw [pow_succ]
  field_simp
  linarith only [large]

end RootSieve
