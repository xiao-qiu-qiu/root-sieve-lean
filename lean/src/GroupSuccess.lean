import GroupHarvest

namespace RootSieve.Group
open Finset Polynomial Real Square
open Jacobsthal.Cartesian Jacobsthal.Denominator Jacobsthal.Lists
open Jacobsthal.Signed.Boundary (block mem_block)
open Signed.Panel (labelled)
open scoped Classical
noncomputable section

structure Success (f : ℤ[X]) (S : Finset ℕ) (ell : ℝ) (Y Q : ℕ) (R : Table)
    (c : (q : ℕ) → ZMod q) (g : GroupKey (depth ell)) (draw : Draw (depth ell) (samples ell))
    (τ : Palette) (r : ℕ) : Prop where
  eligible : Eligible ell (log Y - log Q) Q (bigTerms f ell Y Q S)
  listed : g ∈ (bigTerms f ell Y Q S).image (key ell)
  boxes : draw.box = (fun k => exp (base (g.2 k)))
  picks : ∀ k j, draw.modulus k j ∈ box (g.2 k)
  origin : ∀ p ∈ g.1.primeFactors, (r : ZMod p) = τ p
  valid : Sample.Valid Q g.1 r draw (terms f S (bigTerms f ell Y Q S) ell g draw τ)
    (exp (gain ell/20))
  mean : ((labelled R Q).card : ℝ) * exp (-1.1 * gain ell) ≤
    ∑ q ∈ labelled R Q,
      Sample.score Y (terms f S (bigTerms f ell Y Q S) ell g draw τ) q (c q).val

variable {f : ℤ[X]} {a ell H : ℝ} {Y Q : ℕ} {S : Finset ℕ} {R : Table}
  {T : Finset (Finset ℕ)} {g : GroupKey (depth ell)} {τ : Palette}
  {draw : Draw (depth ell) (samples ell)}

private theorem entry_eq (ok : Eligible ell H Q T) (c : (q : ℕ) → ZMod q)
    (i : Choice (depth ell) (samples ell)) :
    groupValue T (key ell) (chooseTuple ell) (payoff f S Y (labelled R Q) c τ) g
      (fun k => draw.modulus k (i k)) =
    ∑ q ∈ labelled R Q, (terms f S T ell g draw τ i).coeff *
      discrepancy Y q (c q) (terms f S T ell g draw τ i).s (terms f S T ell g draw τ i).σ := by
  by_cases h : available T ell g (fun k => draw.modulus k (i k))
  · have ht : terms f S T ell g draw τ i =
        ⟨h.choose, restrict τ h.choose, weight f S h.choose⟩ := dite_eq_left h
    obtain ⟨mem, eq, tuple⟩ := h.choose_spec
    rw [groupValue_eq _ ok.unique mem eq tuple, ht]
    rfl
  · have ht : terms f S T ell g draw τ i = ⟨∅, restrict τ ∅, 0⟩ := dite_eq_right h
    rw [groupValue_zero _ h, ht]
    simp

private theorem sample_mean (ok : Eligible ell H Q T) (large : 100 ≤ ell)
    (c : (q : ℕ) → ZMod q)
    (high : (samples ell : ℝ) ^ depth ell * (((labelled R Q).card : ℝ) * exp (-1.1 * gain ell)) ≤
      ∑ i : Choice (depth ell) (samples ell),
        groupValue T (key ell) (chooseTuple ell) (payoff f S Y (labelled R Q) c τ) g
          (fun k => draw.modulus k (i k))) :
    ((labelled R Q).card : ℝ) * exp (-1.1 * gain ell) ≤
      ∑ q ∈ labelled R Q, Sample.score Y (terms f S T ell g draw τ) q (c q).val := by
  have pos := Nat.cast_pos (α := ℝ) |>.mpr (sample_pos (by linarith : 0 ≤ ell))
  unfold Sample.score
  rw [← mul_sum, le_inv_mul_iff₀ (by positivity), sum_comm]
  refine high.trans_eq (sum_congr rfl fun i _ => ?_)
  rw [entry_eq ok c i]
  apply sum_congr rfl
  intro q hq
  let : NeZero q := ⟨(mem_block.mp (mem_filter.mp hq).1).2.2.ne_zero⟩
  rw [ZMod.natCast_zmod_val]

theorem successful (full : Full f R) (ext : Marked.Extension f a (cutCost f) ell Y Q S)
    (room : 2*cutCost f*ell ≤ 9*gain ell) (large : 100 ≤ ell) (wide : gap ≤ ell)
    (cost : ∀ (H : ℝ) (Q : ℕ) (T : Finset (Finset ℕ)), Eligible ell H Q T →
      (∑ g ∈ T.image (key ell), ((options g).card : ℝ)) ≤ exp (H + 1.01 * gain ell))
    (hy : 0 < Y) (hq : 0 < Q) (ne : (labelled R Q).Nonempty) (c : (q : ℕ) → ZMod q)
    (profit : ((labelled R Q).card : ℝ) * ((Y : ℝ)/Q) ≤
      ∑ q ∈ labelled R Q, ∑ s ∈ bigTerms f ell Y Q S, ∑ σ ∈ colours R s,
        lambda f S s * discrepancy Y q (c q) s σ) :
    ∃ g draw τ r, Success f S ell Y Q R c g draw τ r := by
  have ok := eligible ext room
  obtain ⟨τ, _, total⟩ := choose_palette full c profit
  rw [← exp_log (Nat.cast_pos.mpr hy), ← exp_log (Nat.cast_pos.mpr hq), ← exp_sub] at total
  obtain ⟨g, hg, draw, boxes, picks, high⟩ :=
    harvest ok large wide (cost _ _ _ ok) _ (Nat.cast_pos.mpr (card_pos.mpr ne)) total
  have pos : 0 < g.1 := by
    obtain ⟨s, hs, rfl⟩ := mem_image.mp hg
    exact Nat.pos_of_ne_zero (ok.core hs).1.ne_zero
  obtain ⟨r, hr, hrτ⟩ := origin pos τ
  exact ⟨g, draw, τ, r, ok, hg, boxes, picks, hrτ,
    valid ok hg hr hrτ (fun _ hs => weight_bound hs), sample_mean ok large c high⟩

end
end RootSieve.Group
