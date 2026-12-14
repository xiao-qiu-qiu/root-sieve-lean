import GroupSuccess
import SampleSparse

namespace RootSieve.Sample
open Real Finset Polynomial Filter Square
open RootSieve.Group (Success terms)
open Jacobsthal.Cartesian Jacobsthal.Denominator Jacobsthal.Lists Jacobsthal.Spectrum
open Jacobsthal.Signed.Boundary (block mem_block)
open Signed.Panel (labelled)
open scoped Classical

theorem q14_of_success {f : ℤ[X]} {a ell : ℝ} {Y Q r : ℕ} {S : Finset ℕ}
    {R : Table} {c : (q : ℕ) → ZMod q} {g : GroupKey (depth ell)}
    {draw : Draw (depth ell) (samples ell)} {τ : Palette}
    (success : Success f S ell Y Q R c g draw τ r)
    (ext : Marked.Extension f a (cutCost f) ell Y Q S)
    (yp : 0 < Y) (qp : 0 < Q) (low : 0.36 * log Y ≤ log Q) (high : ell^2 ≤ log Q)
    (many : (Q : ℝ) ≤ exp (2*ell) * (labelled R Q).card)
    (large : 10 ^ 24 ≤ ell) (big : 10 ^ 9 * (300 + 2*cutCost f + gap) ≤ ell)
    (costSmall : fareyFactor ≤ ell) :
    let value := score Y (terms f S (bigTerms f ell Y Q S) ell g draw τ)
    ((labelled R Q).card : ℝ) * exp (-2 * gain ell) ≤
      (((labelled R Q).filter fun q => (c q).val ∈ kept value (exp (-1.2 * gain ell)) q).card : ℝ) ∧
    density (labelled R Q) value (exp (-1.2 * gain ell)) ≤ exp (-100 * gain ell) := by
  have sub : labelled R Q ⊆ block Q := filter_subset _ _
  have largeGain : 100 ≤ gain ell := by
    unfold gain
    nlinarith only [large]
  have small (q : ℕ) (hq : q ∈ labelled R Q) : (c q).val < q := by
    let : NeZero q := ⟨(mem_block.mp (sub hq)).2.2.ne_zero⟩
    exact ZMod.val_lt _
  have full : Full f (rootsAt f) := fun _ _ => rfl
  exact ⟨success.valid.coverage (sample_pos (by linarith)) largeGain sub
      (fun _ hq => Group.fresh success.eligible (sub hq)) (fun q => (c q).val)
      small success.mean,
    sparse ext success.eligible (fun _ hs => (bigTerms_spec full hs).2.2.1)
      success.listed success.boxes success.valid yp qp low high sub many
      (cutCost_pos f) large big costSmall⟩

theorem q14 (f : ℤ[X]) :
    ∀ᶠ ell : ℝ in atTop, ∀ {a : ℝ} {Y Q : ℕ} {S : Finset ℕ} {R : Table} {c : (q : ℕ) → ZMod q},
    Full f R → Marked.Extension f a (cutCost f) ell Y Q S →
    0 < Y → 0 < Q → 0.36 * log Y ≤ log Q → ell^2 ≤ log Q →
    (Q : ℝ) ≤ exp (2*ell) * (labelled R Q).card →
    ((labelled R Q).card : ℝ) * ((Y : ℝ)/Q) ≤
      ∑ q ∈ labelled R Q, ∑ s ∈ bigTerms f ell Y Q S, ∑ σ ∈ colours R s,
        lambda f S s * discrepancy Y q (c q) s σ →
    ∃ g draw τ r, Success f S ell Y Q R c g draw τ r ∧
      let value := score Y (terms f S (bigTerms f ell Y Q S) ell g draw τ)
      ((labelled R Q).card : ℝ) * exp (-2 * gain ell) ≤
        (((labelled R Q).filter fun q => (c q).val ∈ kept value (exp (-1.2 * gain ell)) q).card : ℝ) ∧
      density (labelled R Q) value (exp (-1.2 * gain ell)) ≤ exp (-100 * gain ell) := by
  filter_upwards [Group.q13, eventually_ge_atTop (10 ^ 24 : ℝ),
    eventually_ge_atTop (10 ^ 9 * (300 + 2 * cutCost f + gap)), eventually_ge_atTop fareyFactor]
    with ell catalog large big costSmall a Y Q S R c full ext yp qp low high many profit
  have ne : (labelled R Q).Nonempty := by
    by_contra empty
    rw [not_nonempty_iff_eq_empty.mp empty, card_empty, Nat.cast_zero, mul_zero] at many
    exact (Nat.cast_pos.mpr qp).not_ge many
  have room : 2 * cutCost f * ell ≤ 9 * gain ell := by
    unfold gain
    have le : 2 * cutCost f ≤ 9 * 0.0000001 * ell := by
      linarith only [big, gap_large, cutCost_pos f]
    linarith only [mul_le_mul_of_nonneg_right le (by linarith only [large] : 0 ≤ ell)]
  obtain ⟨g, draw, τ, r, success⟩ := Group.successful full ext room (by linarith only [large])
    (by linarith only [big, gap_large, cutCost_pos f]) catalog yp qp ne c profit
  exact ⟨g, draw, τ, r, success,
    q14_of_success success ext yp qp low high many large big costSmall⟩

end RootSieve.Sample
