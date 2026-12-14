import BottomEstimate

namespace RootSieve.Signed
open Finset Filter Real Polynomial

theorem product_bounds {f : ℤ[X]} (hf : NoFixedPrime f) (u : ℝ) :
    0 ≤ productBelow f u ∧ productBelow f u ≤ 1 := by
  have lo (p : ℕ) (hp : p ∈ Nat.primesBelow ⌈exp u⌉₊) : 0 ≤ 1 - density f p := by
    have pp := Nat.prime_of_mem_primesBelow hp
    exact sub_nonneg.mpr ((div_le_one (by exact_mod_cast pp.pos : 0 < (p : ℝ))).mpr
      (Nat.cast_le.mpr (local_bounds hf pp).2.le))
  exact ⟨prod_nonneg lo, prod_le_one₀ lo (fun _ _ => sub_le_self _ (by unfold density; positivity))⟩

theorem bottom_count {f : ℤ[X]} (hf : NoFixedPrime f)
    (q1 : BandQ1 (fun p => (rootsAt f p).card)) {V : ℝ}
    (hlim : ∀ N : ℕ, ∀ᶠ t : ℝ in atTop, |t * productBelow f t - V| ≤ 1 / t ^ N) :
    ∀ᶠ h : ℝ in atTop, ∀ (R : Table) (m : ℕ), Full f R → RealFrame m h →
      |(count R m (bottom h) : ℝ) - exp h * (V / bottom h)| ≤ 7 * exp h / h ^ 1600 := by
  have tiny := (isLittleO_pow_exp_pos_mul_atTop 1600 zero_lt_one).bound one_pos
  filter_upwards [bottom_estimate hf q1, bottom_square, bottom_grows.eventually_ge_atTop 1,
    bottom_grows.eventually (hlim 3200), eventually_gt_atTop (0 : ℝ), tiny]
    with h small hb big prod hp asym R m full frame
  have bp := hb.1
  have bound : h ^ 1600 ≤ exp h := by
    simpa only [one_mul, Real.norm_eq_abs, abs_of_pos (pow_pos hp _), abs_of_pos (exp_pos _)]
      using asym
  have lim : |productBelow f (bottom h) - V / bottom h| ≤ 1 / h ^ 1600 := by
    rw [show productBelow f (bottom h) - V / bottom h =
      (bottom h * productBelow f (bottom h) - V) / bottom h by field_simp,
      abs_div, abs_of_pos bp]
    apply (div_le_self (abs_nonneg _) big).trans
    apply prod.trans
    refine div_le_div_of_nonneg_left zero_le_one (by positivity) ?_
    simpa only [← pow_mul] using pow_le_pow_left₀ hp.le hb.2 1600
  have rnd : |(m : ℝ) * productBelow f (bottom h) - exp h * productBelow f (bottom h)| ≤
      exp h / h ^ 1600 := by
    obtain ⟨lo, hi⟩ := product_bounds hf (bottom h)
    rw [← sub_mul, abs_mul, abs_of_nonneg lo]
    exact ((mul_le_of_le_one_left lo frame.error).trans hi).trans
      ((one_le_div (by positivity)).mpr bound)
  have main := mul_le_mul_of_nonneg_left lim (exp_pos h).le
  rw [← abs_of_pos (exp_pos h), ← abs_mul, abs_of_pos (exp_pos h), mul_sub] at main
  refine (abs_sub_le _ ((m : ℝ) * productBelow f (bottom h)) _).trans ?_
  refine (add_le_add (small R m full frame) ((abs_sub_le _ (exp h * productBelow f (bottom h))
    _).trans (add_le_add rnd main))).trans_eq ?_
  ring

end RootSieve.Signed
