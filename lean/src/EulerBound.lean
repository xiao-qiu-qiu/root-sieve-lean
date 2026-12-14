import LargeSieve
import TruncatedProduct
import LogMoment

namespace RootSieve
open Finset Real Polynomial Filter

theorem ratio_bounds {f : ℤ[X]} (hf : NoFixedPrime f) {p : ℕ} (hp : p.Prime) :
    ((rootsAt f p).card : ℝ) / p ≤ log (1 + ratio f p) ∧
    ratio f p ≤ (f.natDegree : ℝ) * (f.natDegree + 1 : ℝ) / p := by
  obtain ⟨deg, lt⟩ := local_bounds hf hp
  let r : ℝ := (rootsAt f p).card
  let d : ℝ := f.natDegree
  have rd : r ≤ d := Nat.cast_le.mpr deg
  have rn : 0 ≤ r := Nat.cast_nonneg _
  have pp : 0 < (p : ℝ) := by exact_mod_cast hp.pos
  have diff : r + 1 ≤ (p : ℝ) := by
    unfold r
    exact_mod_cast (show (rootsAt f p).card + 1 ≤ p from lt)
  have pos : 0 < (p : ℝ) - r := by linarith
  constructor
  · have h := log_le_sub_one_of_pos (div_pos pos pp)
    have e : 1 + ratio f p = (((p : ℝ) - r) / p)⁻¹ := by
      change 1 + r / (p - r) = _
      rw [inv_div]
      field_simp
      ring
    rw [e, log_inv]
    rw [sub_div, div_self pp.ne'] at h
    rw [sub_div, div_self pp.ne']
    linarith
  · change r / (p - r) ≤ d * (d + 1) / p
    rw [div_le_div_iff₀ pos pp, mul_assoc]
    have h : (p : ℝ) ≤ (d + 1) * (p - r) := by
      nlinarith [mul_le_mul_of_nonneg_left (show 1 ≤ (p : ℝ) - r by linarith) (rn.trans rd)]
    exact mul_le_mul rd h pp.le (rn.trans rd)

def RootHarmonic (f : ℤ[X]) : Prop :=
  ∃ K : ℝ, ∀ᶠ x : ℝ in atTop,
    log (log x) - K ≤ ∑ p ∈ Nat.primesLE ⌊x⌋₊, ((rootsAt f p).card : ℝ) / p

theorem euler_lower {f : ℤ[X]} (hf : NoFixedPrime f) (harm : RootHarmonic f) :
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ x : ℝ in atTop,
      a * log x ≤ ∏ p ∈ Nat.primesLE ⌊x⌋₊, (1 + ratio f p) := by
  obtain ⟨K, bound⟩ := harm
  refine ⟨exp (-K), exp_pos _, ?_⟩
  filter_upwards [bound, eventually_gt_atTop (1 : ℝ)] with x h hx
  have pos (p : ℕ) : 0 < 1 + ratio f p := add_pos_of_pos_of_nonneg one_pos (ratio_nonneg hf p)
  apply (log_le_log_iff (mul_pos (exp_pos _) (log_pos hx)) (prod_pos fun p _ => pos p)).mp
  rw [log_mul (exp_pos _).ne' (log_pos hx).ne', log_exp, log_prod (fun p _ => (pos p).ne'),
    add_comm, ← sub_eq_add_neg]
  exact h.trans (sum_le_sum fun p hp => (ratio_bounds hf (Nat.prime_of_mem_primesLE hp)).1)

theorem ratio_moment {f : ℤ[X]} (hf : NoFixedPrime f) :
    ∃ B : ℝ, 0 < B ∧ ∀ x : ℝ, 2 ≤ x →
      ∑ p ∈ Nat.primesLE ⌊x⌋₊, ratio f p * log p ≤ B * log x := by
  obtain ⟨C, hc, bound⟩ := log_moment
  let d := (f.natDegree : ℝ) * (f.natDegree + 1 : ℝ)
  have dn : 0 ≤ d := by unfold d; positivity
  refine ⟨d * C + 1, by positivity, ?_⟩
  intro x hx
  have lx := log_nonneg (show 1 ≤ x by linarith)
  calc
    _ ≤ ∑ p ∈ Nat.primesLE ⌊x⌋₊, d * (log p / p) := by
      apply sum_le_sum
      intro p hp
      have prime := Nat.prime_of_mem_primesLE hp
      have pl := log_nonneg (show (1 : ℝ) ≤ p by exact_mod_cast prime.one_le)
      exact (mul_le_mul_of_nonneg_right (ratio_bounds hf prime).2 pl).trans_eq (by unfold d; ring)
    _ ≤ d * (C * log x) := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (bound x hx) dn
    _ ≤ _ := by linarith

theorem denominator_lower {f : ℤ[X]} (hf : NoFixedPrime f) (harm : RootHarmonic f) :
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ Q : ℕ in atTop, b * log Q ≤ denominator f Q := by
  obtain ⟨a, ha, euler⟩ := euler_lower hf harm
  obtain ⟨B, hb, moment⟩ := ratio_moment hf
  have tend : Tendsto (fun Q : ℕ => exp (log Q / (2 * B))) atTop atTop :=
    tendsto_exp_atTop.comp ((tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).atTop_div_const
      (by positivity : 0 < 2 * B))
  refine ⟨a / (4 * B), by positivity, ?_⟩
  filter_upwards [eventually_gt_atTop (1 : ℕ), tend.eventually euler,
    tend.eventually_ge_atTop 2] with Q hq he hx
  let x := exp (log Q / (2 * B))
  have lg : log x = log Q / (2 * B) := log_exp _
  have small := (moment x hx).trans_eq (show B * log x = log Q / 2 by rw [lg]; field_simp)
  have trunc := truncated_product (Nat.primesLE ⌊x⌋₊) (ratio f) Q hq
    (fun _ hp => Nat.prime_of_mem_primesLE hp) (ratio_nonneg hf) small
  apply le_trans _ trunc
  apply le_trans _ (div_le_div_of_nonneg_right he (by norm_num : (0 : ℝ) ≤ 2))
  change _ ≤ a * log x / 2
  rw [lg]
  exact le_of_eq (by ring)

end RootSieve
