import Middle
import Conjectures.Goldbach.MontgomeryVaughan1973ExplicitBrunTitchmarsh.WeightedRoughSieve

namespace RootSieve
open Finset Polynomial Real
open AnalyticNumberTheory.AnalyticTools AnalyticNumberTheory.SieveMethods

noncomputable def shifted (R : Table) (a : ℤ) (p : ℕ) :=
  (R p).image (fun x => (x - (a : ZMod p) + 1).val)

theorem shifted_card (R : Table) (a : ℤ) {p : ℕ} (hp : p.Prime) :
    (shifted R a p).card = (R p).card := by
  let : NeZero p := ⟨hp.ne_zero⟩
  apply card_image_of_injective
  intro x y eq
  exact sub_left_inj.mp (add_right_cancel (ZMod.val_injective p eq))

noncomputable def ratio (f : ℤ[X]) (p : ℕ) : ℝ :=
  (rootsAt f p).card / ((p : ℝ) - (rootsAt f p).card)

noncomputable def denominator (f : ℤ[X]) (Q : ℕ) : ℝ :=
  ∑ d ∈ (Icc 1 Q).filter Squarefree, ∏ p ∈ d.primeFactors, ratio f p

theorem weighted_bound {f : ℤ[X]} {R : Table} (hf : NoFixedPrime f) (full : Full f R)
    (a : ℤ) {m Q : ℕ} (hq : 1 ≤ Q) (level : Q ^ 2 < m) :
    (∑ d ∈ (Icc 1 Q).filter Squarefree, (∏ p ∈ d.primeFactors, ratio f p) /
      fareySieveCost m Q d) * (survivors R a m).card ≤ 1 := by
  classical
  let T := (survivors R a m).image (fun i => i + 1)
  have inside : T ⊆ Ioc 0 (0 + m) := by
    intro n hn
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hn
    have := mem_range.mp (mem_filter.mp hi).1
    exact mem_Ioc.mpr ⟨by omega, by omega⟩
  have valid (p : ℕ) (hp : p.Prime) (_ : p ≤ Q) :
      shifted R a p ⊆ range p ∧ (shifted R a p).card < p := by
    let : NeZero p := ⟨hp.ne_zero⟩
    rw [shifted_card R a hp, full p hp]
    refine ⟨?_, (local_bounds hf hp).2⟩
    intro n hn
    obtain ⟨x, _, rfl⟩ := mem_image.mp hn
    exact mem_range.mpr (ZMod.val_lt _)
  have avoids (p : ℕ) (hp : p.Prime) (le : p ≤ Q) (n : ℕ) (hn : n ∈ T) :
      n % p ∉ shifted R a p := by
    let : NeZero p := ⟨hp.ne_zero⟩
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hn
    intro hx
    obtain ⟨x, h, eq⟩ := mem_image.mp hx
    rw [← ZMod.val_natCast, Nat.cast_add, Nat.cast_one] at eq
    have he := add_right_cancel (ZMod.val_injective p eq)
    apply (mem_filter.mp hi).2 p hp ((Nat.pow_le_pow_left le 2).trans_lt level)
    rw [hit, Int.cast_add, Int.cast_natCast, ← he, add_sub_cancel]
    exact h
  have weight (d : ℕ) : sieveWeight (shifted R a) d = ∏ p ∈ d.primeFactors, ratio f p := by
    apply prod_congr rfl
    intro p hp
    have prime := (Nat.mem_primeFactors.mp hp).1
    rw [shifted_card R a prime, full p prime, ratio]
  have h := weighted_arithmetic_large_sieve_card _ hq T inside valid avoids
  have card : T.card = (survivors R a m).card :=
    card_image_of_injective _ (fun _ _ eq => Nat.add_right_cancel eq)
  simpa only [weight, card] using h

theorem ratio_nonneg {f : ℤ[X]} (hf : NoFixedPrime f) (p : ℕ) : 0 ≤ ratio f p := by
  by_cases hp : p.Prime
  · have lt : ((rootsAt f p).card : ℝ) < p := by exact_mod_cast (local_bounds hf hp).2
    exact div_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr lt.le)
  · simp [ratio, rootsAt, hp]

theorem denominator_bound {f : ℤ[X]} {R : Table} (hf : NoFixedPrime f) (full : Full f R)
    (a : ℤ) {m Q : ℕ} (hq : 1 ≤ Q) (level : Q ^ 2 < m) :
    denominator f Q * (survivors R a m).card ≤ 3 * (m : ℝ) := by
  have mp : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hilbert : weightedHilbertConstant / π ≤ 2 :=
    (div_le_iff₀ pi_pos).mpr (by linarith only [weightedHilbertConstant_lt, Real.pi_gt_d2])
  have h := weighted_bound hf full a hq level
  have aux : denominator f Q ≤ 3 * (m : ℝ) *
      ∑ d ∈ (Icc 1 Q).filter Squarefree, (∏ p ∈ d.primeFactors, ratio f p) /
        fareySieveCost m Q d := by
    rw [denominator, mul_sum]
    apply sum_le_sum
    intro d hd
    have le : (d : ℝ) ≤ Q := Nat.cast_le.mpr (mem_Icc.mp (mem_filter.mp hd).1).2
    have sq : (Q : ℝ)^2 < m := by exact_mod_cast level
    have cost : fareySieveCost m Q d ≤ 3 * (m : ℝ) := by
      unfold fareySieveCost
      have b : weightedHilbertConstant / π * d * Q ≤ 2 * (Q : ℝ) * Q := by gcongr
      nlinarith only [b, sq]
    have pos : 0 < fareySieveCost m Q d := by
      have := weightedHilbertConstant_pos
      unfold fareySieveCost
      positivity
    rw [← mul_div_assoc, le_div_iff₀ pos, mul_comm (3 * (m : ℝ))]
    exact mul_le_mul_of_nonneg_left cost (prod_nonneg fun p _ => ratio_nonneg hf p)
  apply (mul_le_mul_of_nonneg_right aux (Nat.cast_nonneg _)).trans
  rw [mul_assoc]
  exact mul_le_of_le_one_right (by positivity) h

end RootSieve
