import SampleDensity
import SampleLength
import JacobsthalCopyScale

namespace RootSieve.Sample
open Real Finset Polynomial
open Jacobsthal.Cartesian Jacobsthal.Denominator Jacobsthal.Lists Jacobsthal.Spectrum
open Jacobsthal.Signed.Boundary (block mem_block)
open Jacobsthal.Square (size)
open scoped Classical

private theorem moderate {ell A : ℝ} (ap : 0 < A) (large : 10 ^ 24 ≤ ell)
    (big : 10 ^ 9 * (300 + 2*A + gap) ≤ ell) (costSmall : fareyFactor ≤ ell) :
    4 * fareyFactor * (exp ((2*A + 100 + gap) * ell) + 1) * exp (2*ell) ≤
      exp (gain ell / 20) ^ 1950 := by
  have pos : 0 < ell := by linarith
  have factor := fareyFactor_pos
  have wide : 0 ≤ gap := by linarith only [gap_large]
  have four : 4 ≤ exp ell := by linarith only [large, add_one_le_exp ell]
  have cost : fareyFactor ≤ exp ell := by linarith only [costSmall, add_one_le_exp ell]
  have extra : exp ((2*A + 100 + gap) * ell) + 1 ≤ exp ((2*A + 100 + gap) * ell) * exp ell := by
    have one : 1 ≤ exp ((2*A + 100 + gap) * ell) := one_le_exp_iff.mpr (by positivity)
    linarith only [one, mul_le_mul_of_nonneg_left four (exp_pos ((2*A + 100 + gap) * ell)).le]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul
    (mul_le_mul four cost factor.le (exp_pos _).le) extra (by positivity) (by positivity))
    (exp_pos (2*ell)).le).trans ?_
  rw [← exp_add, ← exp_add, ← exp_add, ← exp_add, ← exp_nat_mul, exp_le_exp]
  push_cast
  unfold gain
  linarith only [mul_le_mul_of_nonneg_right big pos.le, sq_nonneg ell, pos]

theorem sparse {f : ℤ[X]} {a A ell : ℝ} {Y Q r : ℕ} {S P : Finset ℕ}
    {T : Finset (Finset ℕ)} {g : GroupKey (depth ell)}
    {draw : Draw (depth ell) (samples ell)} {terms : Choice (depth ell) (samples ell) → Term}
    (ext : Marked.Extension f a A ell Y Q S)
    (ok : Group.Eligible ell (log Y - log Q) Q T)
    (lower : ∀ s ∈ T, exp (log Y - log Q - 2*A*ell) < size s)
    (listed : g ∈ T.image (key ell)) (scales : draw.box = fun i => exp (base (g.2 i)))
    (valid : Valid Q g.1 r draw terms (exp (gain ell/20)))
    (yp : 0 < Y) (qp : 0 < Q) (low : 0.36 * log Y ≤ log Q) (high : ell^2 ≤ log Q)
    (sub : P ⊆ block Q) (many : (Q : ℝ) ≤ exp (2*ell) * P.card)
    (ap : 0 < A) (large : 10 ^ 24 ≤ ell)
    (big : 10 ^ 9 * (300 + 2*A + gap) ≤ ell) (costSmall : fareyFactor ≤ ell) :
    density P (score Y terms) (exp (-1.2 * gain ell)) ≤ exp (-100 * gain ell) := by
  have ep : 0 ≤ ell := by linarith
  have ne : P.Nonempty := by
    by_contra empty
    rw [not_nonempty_iff_eq_empty.mp empty, card_empty, Nat.cast_zero, mul_zero] at many
    exact (Nat.cast_pos.mpr qp).not_ge many
  have small : 1 / exp (gain ell / 20) ^ 24 = exp (-1.2 * gain ell) := by
    rw [← exp_nat_mul, one_div, ← exp_neg]
    congr 1
    push_cast
    ring
  have saving : 1 / (exp (gain ell / 20) ^ 20) ^ 100 = exp (-100 * gain ell) := by
    rw [← exp_nat_mul, ← exp_nat_mul, one_div, ← exp_neg]
    congr 1
    push_cast
    ring
  have room : 100 * A * ell ≤ ell ^ 2 := by
    rw [sq]
    exact mul_le_mul_of_nonneg_right (by linarith only [big, gap_large, ap]) ep
  have window := weighted_length ok lower listed scales yp qp ap (by linarith)
    (by linarith only [big, gap_large, ap]) r
  rw [← small, ← saving]
  exact valid.density_bound (sample_pos ep) (exp_pos _) qp sub ne
    (short ext ok lower listed yp qp low high room r) (exp_pos _).le
    (fun _ hq => replace_small large high (mem_block.mp (sub hq)).1)
    (copies_long large) (copies_short large high) many window (moderate ap large big costSmall)

end RootSieve.Sample
