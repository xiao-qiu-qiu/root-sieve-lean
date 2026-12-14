import LargeSieve

namespace RootSieve
open Finset Polynomial Real
open AnalyticNumberTheory.AnalyticTools AnalyticNumberTheory.SieveMethods

theorem cost_difference {m Q d : ℕ} (hm : 0 < m) :
    1 - (m : ℝ) / fareySieveCost m Q d ≤ (2 * (Q : ℝ) / m) * d := by
  have mp : 0 < (m : ℝ) := by exact_mod_cast hm
  have hilbert : weightedHilbertConstant / π ≤ 2 :=
    (div_le_iff₀ pi_pos).mpr (by linarith only [weightedHilbertConstant_lt, Real.pi_gt_d2])
  let u := weightedHilbertConstant / π * d * Q
  have nn : 0 ≤ u := by
    have := weightedHilbertConstant_pos
    unfold u
    positivity
  change 1 - (m : ℝ) / (m + u) ≤ _
  calc
    _ = u / (m + u) := by field_simp; ring
    _ ≤ 2 * (d : ℝ) * Q / m := by unfold u; gcongr; exact le_add_of_nonneg_right nn
    _ = _ := by ring

theorem sharp_cost {f : ℤ[X]} {R : Table} (hf : NoFixedPrime f) (full : Full f R)
    (a : ℤ) {m Q : ℕ} (hq : 1 ≤ Q) (level : Q ^ 2 < m) {B : ℝ} (hb : 0 < B)
    (moment : ∑ d ∈ (Icc 1 Q).filter Squarefree,
      (∏ p ∈ d.primeFactors, ratio f p) * (d : ℝ) ≤ B * Q) :
    (denominator f Q - 2 * B) * (survivors R a m).card ≤ m := by
  have mp : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  let S := (Icc 1 Q).filter Squarefree
  let W (d : ℕ) := ∏ p ∈ d.primeFactors, ratio f p
  have err : denominator f Q - m * (∑ d ∈ S, W d / fareySieveCost m Q d) ≤ 2 * B := by
    calc
      _ ≤ 2 * (Q : ℝ) / m * ∑ d ∈ S, W d * d := by
        rw [denominator, mul_sum, ← sum_sub_distrib, mul_sum]
        apply sum_le_sum
        intro d _
        have pos : 0 ≤ W d := prod_nonneg fun p _ => ratio_nonneg hf p
        have t := mul_le_mul_of_nonneg_left (cost_difference (Q := Q) (d := d)
          (show 0 < m by omega)) pos
        change W d - _ ≤ _
        convert t using 1 <;> ring
      _ ≤ 2 * (Q : ℝ) / m * (B * Q) := mul_le_mul_of_nonneg_left moment (by positivity)
      _ ≤ _ := by
        have sq : (Q : ℝ)^2 < m := by exact_mod_cast level
        field_simp
        nlinarith
  have bound := weighted_bound hf full a hq level
  apply (mul_le_mul_of_nonneg_right (sub_le_comm.mp err) (Nat.cast_nonneg _)).trans
  rw [mul_assoc]
  exact mul_le_of_le_one_right mp.le bound

end RootSieve
