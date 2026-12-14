import GroupTerms
import CostTerms

namespace RootSieve.Group
open Finset Polynomial Real Square
open Jacobsthal.Cartesian Jacobsthal.Denominator Jacobsthal.Lists
open Signed.Panel (labelled)
open scoped Classical
noncomputable section

variable {f : ℤ[X]} {a ell H : ℝ} {Y Q : ℕ} {S : Finset ℕ} {R : Table}
  {T : Finset (Finset ℕ)}

theorem eligible (ext : Marked.Extension f a (cutCost f) ell Y Q S)
    (room : 2*cutCost f*ell ≤ 9*gain ell) :
    Eligible ell (log Y - log Q) Q (bigTerms f ell Y Q S) := by
  have full : Full f (rootsAt f) := fun _ _ => rfl
  constructor
  · intro s hs p hp
    have mem := mem_powerset.mp (bigTerms_spec full hs).1 hp
    exact ⟨pool_prime mem, pool_lt ext.small mem⟩
  · intro s hs
    obtain ⟨_, act, size, _⟩ := bigTerms_spec full hs
    exact slot_count ext act room size
  · intro s hs
    exact size_bound ext (bigTerms_spec full hs).2.1

private theorem draw_choice (ok : Eligible ell H Q T) (large : 100 ≤ ell) (wide : gap ≤ ell)
    {g : GroupKey (depth ell)} (present : g ∈ T.image (key ell))
    {v : (Fin (depth ell) → ℕ) → ℝ} {target : ℝ}
    (high : (options g).card * target ≤ ∑ t ∈ options g, v t) :
    ∃ draw : Draw (depth ell) (samples ell),
      draw.box = (fun k => exp (base (g.2 k))) ∧
      (∀ k j, draw.modulus k j ∈ box (g.2 k)) ∧
      (samples ell : ℝ) ^ depth ell * target ≤
        ∑ i : Choice (depth ell) (samples ell), v (fun k => draw.modulus k (i k)) := by
  obtain ⟨s, hs, rfl⟩ := mem_image.mp present
  refine sample_draw (sample_pos (by linarith)) (fun _ => exp_pos _)
    ?_ ?_ (fun _ _ => coherent_boxes _ _) v high
  · intro k p hp
    obtain ⟨prime, above, _⟩ := mem_bin.mp hp
    exact ⟨(le_log_iff_exp_le (Nat.cast_pos.mpr prime.pos)).mp above.le, prime⟩
  intro k
  have lo := (supply_mem (ok.supplied hs k)).2.1
  have hi := (mem_bin.mp ((mem_arrangements.mp (ok.fits hs)).1 k)).2.2
  exact room large wide (lo.le.trans hi)

theorem harvest (ok : Eligible ell H Q T) (large : 100 ≤ ell) (wide : gap ≤ ell)
    (cost : (∑ g ∈ T.image (key ell), ((options g).card : ℝ)) ≤ exp (H + 1.01 * gain ell))
    (v : Finset ℕ → ℝ) {count : ℝ} (pos : 0 < count)
    (total : count * exp H ≤ ∑ s ∈ T, v s) :
    ∃ g ∈ T.image (key ell), ∃ draw : Draw (depth ell) (samples ell),
      draw.box = (fun k => exp (base (g.2 k))) ∧
      (∀ k j, draw.modulus k j ∈ box (g.2 k)) ∧
      (samples ell : ℝ) ^ depth ell * (count * exp (-1.1 * gain ell)) ≤
        ∑ i : Choice (depth ell) (samples ell),
          groupValue T (key ell) (chooseTuple ell) v g (fun k => draw.modulus k (i k)) := by
  have ne : T.Nonempty := by
    by_contra empty
    rw [not_nonempty_iff_eq_empty.mp empty, sum_empty] at total
    exact total.not_gt (by positivity)
  have enough : (∑ g ∈ T.image (key ell), ((options g).card : ℝ)) *
      (count * exp (-1.1 * gain ell)) ≤ ∑ s ∈ T, v s := by
    refine le_trans ((mul_le_mul_of_nonneg_right cost (by positivity)).trans ?_) total
    rw [mul_left_comm, ← exp_add]
    have hg : 0 ≤ gain ell := by unfold gain; positivity
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) pos.le
  obtain ⟨g, hg, high⟩ := group_choice T (key ell) (chooseTuple ell) options v ne
    (fun _ hs => ok.fits hs) enough
  exact ⟨g, hg, draw_choice ok large wide hg high⟩

private theorem weight_eq (full : Full f R) {s : Finset ℕ} (hs : s ∈ support S) :
    weight f S s = lambda f S s * ((colours R s).card : ℝ) := by
  rw [weight, colours_card]
  congr 2
  exact prod_congr rfl fun p hp => (full p (pool_prime (mem_powerset.mp hs hp))).symm

theorem weight_bound {s : Finset ℕ} (hs : s ∈ bigTerms f ell Y Q S) :
    |weight f S s| ≤ exp (gain ell/20) := by
  have full : Full f (rootsAt f) := fun _ _ => rfl
  have spec := bigTerms_spec full hs
  rw [weight_eq full spec.1, abs_mul, Nat.abs_cast]
  exact spec.2.2.2.2

def payoff (f : ℤ[X]) (S : Finset ℕ) (Y : ℕ) (P : Finset ℕ)
    (c : (q : ℕ) → ZMod q) (τ : Palette) (s : Finset ℕ) :=
  ∑ q ∈ P, weight f S s * discrepancy Y q (c q) s (restrict τ s)

theorem choose_palette (full : Full f R) (c : (q : ℕ) → ZMod q)
    (profit : ((labelled R Q).card : ℝ) * ((Y : ℝ)/Q) ≤
      ∑ q ∈ labelled R Q, ∑ s ∈ bigTerms f ell Y Q S, ∑ σ ∈ colours R s,
        lambda f S s * discrepancy Y q (c q) s σ) :
    ∃ τ : Palette, (∀ s ∈ bigTerms f ell Y Q S, restrict τ s ∈ colours R s) ∧
      ((labelled R Q).card : ℝ) * ((Y : ℝ)/Q) ≤
        ∑ s ∈ bigTerms f ell Y Q S, payoff f S Y (labelled R Q) c τ s := by
  let v (s : Finset ℕ) (σ : Colour s) :=
    ∑ q ∈ labelled R Q, lambda f S s * discrepancy Y q (c q) s σ
  obtain ⟨τ, hτ, good⟩ := select_colours R (bigTerms f ell Y Q S)
    (fun _ hs => (bigTerms_spec full hs).2.2.2.1) v
  refine ⟨τ, hτ, le_trans (profit.trans ?_) (le_trans good ?_)⟩
  · rw [sum_comm]
    exact le_of_eq (sum_congr rfl fun _ _ => sum_comm)
  · apply sum_le_sum
    intro s hs
    rw [payoff, weight_eq full (bigTerms_spec full hs).1]
    unfold v
    rw [mul_sum]
    exact sum_le_sum fun q _ => le_of_eq (by ring)

end
end RootSieve.Group
