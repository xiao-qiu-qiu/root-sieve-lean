import Mathlib.NumberTheory.AbelSummation
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.PSeries

namespace RootSieve
open Filter Finset MeasureTheory Real

/-- The error in Abel summation with weight 1/t is integrable at infinity. -/
private theorem prime_log_integral {a x : ℝ} (ha : 1 < a) (hx : a ≤ x) (S : ℝ → ℝ)
    (hint : IntervalIntegrable (fun t => deriv (fun u : ℝ => u⁻¹) t * S t) volume a x)
    (h : ∀ t ≥ a, |S t - t| ≤ 3 * t / log t ^ (2 : ℝ)) :
    |(∫ t in a..x, deriv (fun u : ℝ => u⁻¹) t * S t) + (log x - log a)| ≤ 3 / log a := by
  have ha0 := zero_lt_one.trans ha
  have hx0 := ha0.trans_le hx
  have pos (t : ℝ) (ht : t ∈ Set.uIcc a x) : 1 < t := by
    rw [Set.uIcc_of_le hx] at ht
    exact ha.trans_le ht.1
  have hi : IntervalIntegrable (fun t : ℝ => t⁻¹) volume a x := by
    apply ContinuousOn.intervalIntegrable
    exact (continuousOn_id' _).inv₀ fun t ht => (zero_lt_one.trans (pos t ht)).ne'
  have he : IntervalIntegrable (fun t : ℝ => 3 * (t⁻¹ / log t ^ 2)) volume a x := by
    apply ContinuousOn.intervalIntegrable
    intro t ht
    have ht0 := (zero_lt_one.trans (pos t ht)).ne'
    have hl := pow_ne_zero 2 (log_pos (pos t ht)).ne'
    apply ContinuousAt.continuousWithinAt
    fun_prop
  have nozero : (0 : ℝ) ∉ Set.uIcc a x := fun h0 => (by linarith [pos 0 h0])
  rw [← log_div hx0.ne' ha0.ne', ← integral_inv nozero, ← intervalIntegral.integral_add hint hi,
    ← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le hx ?_ he).trans ?_
  · apply Eventually.of_forall
    intro t ht
    have ht0 := ha0.trans ht.1
    have err := h t ht.1.le
    rw [rpow_two] at err
    rw [Real.norm_eq_abs, (hasDerivAt_inv ht0.ne').deriv,
      show -(t ^ 2)⁻¹ * S t + t⁻¹ = -(S t - t) / t ^ 2 by field_simp; ring,
      abs_div, abs_neg, abs_of_pos (sq_pos_of_pos ht0)]
    exact (div_le_div_of_nonneg_right err (sq_nonneg t)).trans_eq (by field_simp)
  · rw [intervalIntegral.integral_const_mul, integral_inv_div_log_sq ha (ha.trans_le hx),
      div_eq_mul_inv]
    have := inv_nonneg.mpr (log_pos (ha.trans_le hx)).le
    linarith

/-- First prime moment used in Q4, including bounded real cutoffs. -/
theorem prime_log_asymptotic (ν : ℕ → ℝ) (hν : ∀ p : ℕ, 0 ≤ ν p)
    (h : ∀ᶠ x : ℝ in atTop, |(∑ p ∈ Nat.primesLE ⌊x⌋₊, ν p * log p) - x| ≤
      3 * x / log x ^ (2 : ℝ)) :
    ∃ K : ℝ, ∀ x : ℝ, 1 ≤ x → |(∑ p ∈ Nat.primesLE ⌊x⌋₊, ν p * log p / p) - log x| ≤ K := by
  let c (p : ℕ) := if p.Prime then ν p * log p else 0
  let S (t : ℝ) := ∑ p ∈ Icc 0 ⌊t⌋₊, c p
  let W (t : ℝ) := ∑ p ∈ Icc 0 ⌊t⌋₊, (p : ℝ)⁻¹ * c p
  have W_eq (t : ℝ) : (∑ p ∈ Nat.primesLE ⌊t⌋₊, ν p * log p / p) = W t := by
    rw [Nat.primesLE_eq_filter_range, Nat.range_succ_eq_Icc_zero, sum_filter]
    apply sum_congr rfl
    intro p _
    by_cases hp : p.Prime <;> simp [c, hp, div_eq_inv_mul]
  obtain ⟨a, ha⟩ := eventually_atTop.mp ((h.and (eventually_gt_atTop (1 : ℝ))).and
    (tendsto_log_atTop.eventually_ge_atTop 1))
  have ha1 := (ha a le_rfl).1.2
  have ha0 := zero_lt_one.trans ha1
  have err (t : ℝ) (ht : a ≤ t) : |S t - t| ≤ 3 * t / log t ^ (2 : ℝ) := by
    have ht' := (ha t ht).1.1
    rw [Nat.primesLE_eq_filter_range, Nat.range_succ_eq_Icc_zero, sum_filter] at ht'
    exact ht'
  have cn (p : ℕ) : 0 ≤ (p : ℝ)⁻¹ * c p := by
    apply mul_nonneg (by positivity)
    exact ite_nonneg (mul_nonneg (hν p) (log_natCast_nonneg _)) le_rfl
  refine ⟨max (W a + log a) (|W a - a⁻¹ * S a - log a| + 4 + 3 / log a), ?_⟩
  intro x hx1
  rw [W_eq]
  rcases le_total x a with hx | hx
  · refine le_trans ?_ (le_max_left ..)
    have low : 0 ≤ W x := sum_nonneg fun p _ => cn p
    have high : W x ≤ W a := sum_le_sum_of_subset_of_nonneg
      (Icc_subset_Icc le_rfl (Nat.floor_mono hx)) (fun p _ _ => cn p)
    have := log_le_log (zero_lt_one.trans_le hx1) hx
    rw [abs_le]
    constructor <;> linarith [log_nonneg hx1]
  refine le_trans ?_ (le_max_right ..)
  have hx0 := ha0.trans_le hx
  have bound : |x⁻¹ * S x| ≤ 4 := by
    have hlog := (ha x hx).2
    have upper : 3 * x / log x ^ (2 : ℝ) ≤ 3 * x := by
      rw [rpow_two]
      exact div_le_self (by positivity) (by nlinarith)
    have e := abs_le.mp ((err x hx).trans upper)
    rw [← div_eq_inv_mul, abs_div, abs_of_pos hx0, div_le_iff₀ hx0, abs_le]
    constructor <;> linarith
  have dh : IntegrableOn (deriv (fun u : ℝ => u⁻¹)) (Set.Icc a x) := by
    apply ContinuousOn.integrableOn_Icc
    refine ContinuousOn.congr (f := fun t => -(t ^ 2)⁻¹) ?_
      (fun _ ht => (hasDerivAt_inv (ha0.trans_le ht.1).ne').deriv)
    intro t ht
    have hn := pow_ne_zero 2 (ha0.trans_le ht.1).ne'
    apply ContinuousAt.continuousWithinAt
    fun_prop
  have hint := (intervalIntegrable_iff_integrableOn_Icc_of_le hx).mpr
    (integrableOn_mul_sum_Icc c (m := 0) ha0.le dh)
  have integral := prime_log_integral ha1 hx S hint err
  have abel := sum_mul_eq_sub_sub_integral_mul c (f := fun u : ℝ => u⁻¹) ha0.le hx
    (fun _ ht => (hasDerivAt_inv (ha0.trans_le ht.1).ne').differentiableAt) dh
  rw [← intervalIntegral.integral_of_le hx] at abel
  have split : W x = W a + ∑ p ∈ Ioc ⌊a⌋₊ ⌊x⌋₊, (p : ℝ)⁻¹ * c p := by
    rw [← sum_union, show Icc 0 ⌊a⌋₊ ∪ Ioc ⌊a⌋₊ ⌊x⌋₊ = Icc 0 ⌊x⌋₊ by
      ext p
      simp only [mem_union, mem_Icc, mem_Ioc]
      have := Nat.floor_mono hx
      omega]
    · exact disjoint_left.mpr fun _ hp hq => (mem_Ioc.mp hq).1.not_ge (mem_Icc.mp hp).2
  rw [split, abel]
  unfold S at *
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp bound, abs_le.mp integral,
    le_abs_self (W a - a⁻¹ * (∑ p ∈ Icc 0 ⌊a⌋₊, c p) - log a),
    neg_le_abs (W a - a⁻¹ * (∑ p ∈ Icc 0 ⌊a⌋₊, c p) - log a)]

private theorem log_sq_summable : Summable (fun n : ℕ => log n / (n : ℝ) ^ 2) := by
  have major := (Real.summable_nat_rpow.mpr (by norm_num : (-3 / 2 : ℝ) < -1)).mul_left 2
  refine Summable.of_nonneg_of_le (fun n => div_nonneg (log_natCast_nonneg n) (sq_nonneg _))
    (fun n => ?_) major
  by_cases hn : n = 0
  · simp [hn]
  have hn0 : 0 < (n : ℝ) := by positivity
  rw [div_le_iff₀ (sq_pos_of_pos hn0), mul_assoc, ← rpow_two, ← rpow_add hn0]
  convert log_le_rpow_div hn0.le (by norm_num : (0 : ℝ) < 1 / 2) using 1
  norm_num
  ring

/-- This also bounds the cost of removing the coprimality condition in Q4. -/
theorem sieve_prime_square_bound (ν : ℕ → ℕ) (B : ℕ)
    (hν : ∀ p : ℕ, p.Prime → ν p ≤ B ∧ ν p < p) :
    ∃ K : ℝ, ∀ P : Finset ℕ, (∀ p ∈ P, Nat.Prime p) →
      ∑ p ∈ P, ((ν p : ℝ) / (p - (ν p : ℝ))) ^ 2 * log p ≤ K := by
  let C : ℝ := B * ((B : ℝ) + 1)
  refine ⟨C ^ 2 * ∑' n : ℕ, log n / (n : ℝ) ^ 2, ?_⟩
  intro P hP
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (log_sq_summable.sum_le_tsum P
    (fun n _ => div_nonneg (log_natCast_nonneg n) (sq_nonneg _))) (sq_nonneg C))
  rw [mul_sum]
  apply sum_le_sum
  intro p hp
  obtain ⟨hb, hlt⟩ := hν p (hP p hp)
  have hp0 : 0 < (p : ℝ) := by exact_mod_cast (hP p hp).pos
  have gap : 1 ≤ (p : ℝ) - ν p := by
    rw [le_sub_iff_add_le, add_comm]
    exact_mod_cast hlt
  have gap0 := zero_lt_one.trans_le gap
  have hn : (ν p : ℝ) ≤ B := by exact_mod_cast hb
  have ratio : (ν p : ℝ) / (p - (ν p : ℝ)) ≤ C / p := by
    rw [div_le_div_iff₀ gap0 hp0]
    have size : (p : ℝ) ≤ ((B : ℝ) + 1) * (p - (ν p : ℝ)) := by
      nlinarith only [hn, mul_le_mul_of_nonneg_left gap (Nat.cast_nonneg B : (0 : ℝ) ≤ B)]
    unfold C
    rw [mul_assoc]
    exact mul_le_mul hn size hp0.le (Nat.cast_nonneg _)
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ratio 2)
    (log_natCast_nonneg p)).trans_eq ?_
  rw [div_pow]
  ring

theorem sieve_prime_log_asymptotic (ν : ℕ → ℕ) (B : ℕ)
    (hν : ∀ p : ℕ, p.Prime → ν p ≤ B ∧ ν p < p)
    (h : ∀ᶠ x : ℝ in atTop, |(∑ p ∈ Nat.primesLE ⌊x⌋₊, (ν p : ℝ) * log p) - x| ≤
      3 * x / log x ^ (2 : ℝ)) :
    ∃ K : ℝ, ∀ x : ℝ, 1 ≤ x →
      |(∑ p ∈ Nat.primesLE ⌊x⌋₊, (ν p : ℝ) / (p - (ν p : ℝ)) * log p) - log x| ≤ K := by
  obtain ⟨K, hK⟩ := prime_log_asymptotic (fun p => ν p) (fun p => Nat.cast_nonneg _) h
  obtain ⟨E, hE⟩ := sieve_prime_square_bound ν B hν
  refine ⟨E + K, ?_⟩
  intro x hx
  refine (abs_sub_le _ (∑ p ∈ Nat.primesLE ⌊x⌋₊, (ν p : ℝ) * log p / p) _).trans
    (add_le_add ?_ (hK x hx))
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_
    (hE (Nat.primesLE ⌊x⌋₊) fun _ hp => Nat.prime_of_mem_primesLE hp))
  apply sum_le_sum
  intro p hp
  have prime := Nat.prime_of_mem_primesLE hp
  have hp0 : 0 < (p : ℝ) := by exact_mod_cast prime.pos
  have gap : 0 < (p : ℝ) - ν p := sub_pos.mpr (by exact_mod_cast (hν p prime).2)
  have hl := log_natCast_nonneg p
  have hn := Nat.cast_nonneg (ν p) (α := ℝ)
  rw [show (ν p : ℝ) / (p - (ν p : ℝ)) * log p - ν p * log p / p =
    ((ν p : ℝ) / (p - (ν p : ℝ))) ^ 2 * log p * ((p - (ν p : ℝ)) / p) by field_simp; ring,
    abs_of_nonneg (by positivity)]
  exact mul_le_of_le_one_right (by positivity) ((div_le_one hp0).mpr (sub_le_self _ hn))

end RootSieve
