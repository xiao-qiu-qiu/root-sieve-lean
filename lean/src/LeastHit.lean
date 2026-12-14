import Compress

namespace RootSieve
open Finset

open scoped Classical in
noncomputable def sift (R : Table) (m z : ℕ) :=
  (range m).filter fun i => ∀ p : ℕ, Nat.Prime p → p < z → ¬ hit R 0 p i

noncomputable def fibre (R : Table) (m p : ℕ) (x : ZMod p) :=
  (sift R m p).filter fun i : ℕ => (i : ZMod p) = x

private theorem sift_step (R : Table) (m p : ℕ) :
    (sift R m p).card = (sift R m (p + 1)).card +
      if p.Prime then ∑ x ∈ R p, (fibre R m p x).card else 0 := by
  classical
  have step : sift R m (p + 1) =
      (sift R m p).filter fun i : ℕ => ¬ (p.Prime ∧ (i : ZMod p) ∈ R p) := by
    ext i
    simp only [sift, mem_filter, hit, zero_add, Int.cast_natCast]
    constructor
    · rintro ⟨hi, free⟩
      exact ⟨⟨hi, fun q hq lt => free q hq (Nat.lt_succ_of_lt lt)⟩,
        fun h => free p h.1 (Nat.lt_succ_self p) h.2⟩
    · rintro ⟨⟨hi, free⟩, avoid⟩
      refine ⟨hi, fun q hq lt => ?_⟩
      rcases (Nat.le_of_lt_succ lt).eq_or_lt with rfl | h
      · exact fun mem => avoid ⟨hq, mem⟩
      · exact free q hq h
  rw [step, add_comm]
  have split := (sift R m p).card_filter_add_card_filter_not
    (fun i : ℕ => p.Prime ∧ (i : ZMod p) ∈ R p)
  by_cases hp : p.Prime
  · rw [ite_eq_left hp, show (∑ x ∈ R p, (fibre R m p x).card) = _ from
      sum_card_fiberwise_eq_card_filter (sift R m p) (R p) (fun i : ℕ => (i : ZMod p))]
    simpa only [hp, true_and] using split.symm
  · simp [hp]

/-- Each position lost as the cutoff rises has a unique first prime and residue. -/
theorem least_hit (R : Table) (m : ℕ) {a z : ℕ} (h : a ≤ z) :
    (sift R m a).card = (sift R m z).card + ∑ p ∈ (Ico a z).filter Nat.Prime,
      ∑ x ∈ R p, (fibre R m p x).card := by
  rw [sum_filter]
  induction z, h using Nat.le_induction with
  | base => simp
  | succ z hz ih =>
    rw [ih, sift_step R m z, sum_Ico_succ_top hz, add_assoc, add_comm _ (∑ _ ∈ Ico a z, _)]

end RootSieve
