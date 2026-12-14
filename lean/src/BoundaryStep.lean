import BoundaryNear
import BoundaryRow
import BoundaryStart

namespace RootSieve.Signed
open Finset Real Filter Polynomial

theorem weight_nonneg (h : ℝ) (p : ℕ) : 0 ≤ weight h p := by
  unfold weight
  positivity

private theorem colour_lower (R : Table) (h : ℝ) (P : Finset ℕ)
    (d : (p : ℕ) → ZMod p → ℝ) (v : ℕ → ℝ) {K C : ℝ} (hk : 0 ≤ K)
    (bound : ∀ p ∈ P, ∀ x ∈ R p, -(K * v p) ≤ d p x)
    (row : ∑ p ∈ P, (R p).card * (weight h p * v p) ≤ C) :
    -(K * C) ≤ ∑ p ∈ P, ∑ x ∈ R p, weight h p * d p x := by
  apply (neg_le_neg (mul_le_mul_of_nonneg_left row hk)).trans
  rw [mul_sum, ← sum_neg_distrib]
  refine sum_le_sum fun p hp => ?_
  rw [show -(K * ((R p).card * (weight h p * v p))) =
    (R p).card * (weight h p * -(K * v p)) by ring, ← nsmul_eq_mul, ← sum_const]
  exact sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (bound p hp x hx) (weight_nonneg h p)

theorem boundary_step {f : ℤ[X]} (hf : NoFixedPrime f)
    (q1 : BandQ1 (fun p => (rootsAt f p).card)) :
    ∀ᶠ h : ℝ in atTop, ∀ (R : Table) (v K J : ℝ) (d : (p : ℕ) → ZMod p → ℝ),
      Full f R → bottom h ≤ v → 2 * v ≤ h → 0 ≤ K → 0 ≤ J →
      (∀ p ∈ band (bottom h) v, ∀ x ∈ R p,
        -(if 2 ≤ (h - log p) / log p then K * rate (h - log p) (log p) else J) ≤ d p x) →
      -((0.999 * K + J * (20 * exp (1.01 * 3))) * rate h v) ≤
        ∑ p ∈ band (bottom h) v, ∑ x ∈ R p, weight h p * d p x := by
  filter_upwards [boundary_row hf q1, near_row hf q1] with h heavy light R v K J d
    full hv vh hk hj step
  let P := band (bottom h) v
  let large (p : ℕ) := 2 ≤ (h - log p) / log p
  have major := colour_lower R h (P.filter large) d (fun p => rate (h - log p) (log p))
    hk (fun p hp x hx => by
      obtain ⟨inP, good⟩ := mem_filter.mp hp
      unfold large at good
      simpa only [ite_eq_left good] using step p inP x hx)
    (heavy R v full hv vh)
  have minor := colour_lower R h (P.filter (fun p => ¬ large p)) d (fun _ => 1)
    hj (fun p hp x hx => by
      obtain ⟨inP, small⟩ := mem_filter.mp hp
      unfold large at small
      simpa only [mul_one, ite_eq_right small] using step p inP x hx)
    (by simpa only [mul_one, rate, P, large] using light R v full hv vh :
      ∑ p ∈ P.filter (fun p => ¬ large p), (R p).card * (weight h p * 1) ≤
        20 * exp (1.01 * 3) * rate h v)
  rw [← sum_filter_add_sum_filter_not _ large]
  refine le_trans ?_ (add_le_add major minor)
  unfold rate
  exact le_of_eq (by ring)

end RootSieve.Signed
