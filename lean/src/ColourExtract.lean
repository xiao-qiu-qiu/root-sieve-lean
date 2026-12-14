import ColourExclude
import ColourCollision

namespace RootSieve.Signed.Node
open Real Filter Polynomial Finset
open scoped Classical

structure Candidates (L : ℝ) (S : Finset (ℕ × ℤ)) : Prop where
  size : (S.card : ℝ) ≤ exp (L / 100)
  den : ∀ j ∈ S, 0 < j.1 ∧ (j.1 : ℝ) ≤ exp (0.2 * L)
  det : ∀ j ∈ S, ∀ k ∈ S, j ≠ k → ((j.1 : ℤ) * k.2 - (k.1 : ℤ) * j.2) ≠ 0 ∧
    (((j.1 : ℤ) * k.2 - (k.1 : ℤ) * j.2).natAbs : ℝ) ≤ exp (2 * L)

private theorem unique_agreement {S : Finset (ℕ × ℤ)} {p : ℕ} (good : ¬ bad S p)
    (x : ZMod p) : ∀ j ∈ S, ∀ k ∈ S, agrees j p x → agrees k p x → j = k := by
  intro j hj k hk aj ak
  by_contra ne
  refine good ⟨j, hj, k, hk, ne, ?_⟩
  unfold agrees at aj ak
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_mul, Int.cast_mul,
    Int.cast_natCast, Int.cast_natCast, ← aj, ← ak, mul_left_comm, sub_self]

theorem colour_extract {f : ℤ[X]} (hf : NoFixedPrime f)
    (q1 : BandQ1 (fun p => (rootsAt f p).card)) (dense : DenseChoices f) {δ : ℝ} (hd : 0 < δ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ X : ℕ in atTop, ∀ (R : Table) (b : ℝ) (S : Finset (ℕ × ℤ))
      (pay : Node → ℝ), Full f R → 0 < b → b ≤ 0.25 * log X → Candidates (log X) S →
      (∀ n, 0 ≤ pay n) →
      (∀ p ∈ band (0.27 * log X) (0.28 * log X), ∀ x ∈ R p,
        ∀ q ∈ band (0.25 * log X) (0.26 * log X), ∀ y ∈ child R p x q,
        excludes S R X p q x y → δ ≤ pay (two R X p q x y)) →
      ρ ≤ total X b (root X R) pay := by
  obtain ⟨A, ha, first⟩ := unambiguous_band hf q1
  obtain ⟨B, hb, second⟩ := dense
  have grow : Tendsto (fun X : ℕ => log X) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine ⟨A * (B * δ), by positivity, ?_⟩
  filter_upwards [grow.eventually first, grow.eventually second]
    with X hA hB R b S pay full bp fits cand nonneg gain
  let P := band (0.27 * log X) (0.28 * log X)
  let Q := band (0.25 * log X) (0.26 * log X)
  let P' := P.filter fun p => 1 ≤ (rootsAt f p).card ∧ ¬ bad S p
  let Q' := Q.filter fun q => 2 ≤ (rootsAt f q).card
  have xp : 0 < log X := by linarith only [bp, fits]
  have lower : A ≤ ∑ p ∈ P', 1 / (p : ℝ) := hA S cand.size cand.det
  have upper : B ≤ ∑ q ∈ Q', 1 / (q : ℝ) := hB
  refine le_trans ?_ (two_extract_fixed R X bp fits pay nonneg)
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (show P' ⊆ P from filter_subset _ _)
    (fun _ _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
      sum_nonneg fun _ _ => mul_nonneg (by positivity) (nonneg _)))
  refine (mul_le_mul_of_nonneg_right lower (mul_pos hb hd).le).trans ?_
  rw [sum_mul]
  apply sum_le_sum
  intro p hp
  obtain ⟨pmem, one, good⟩ := mem_filter.mp hp
  obtain ⟨prime, plo, _⟩ := mem_band.mp pmem
  rw [← full p prime] at one
  obtain ⟨x, hx⟩ := card_pos.mp one
  refine le_trans ?_ (single_le_sum (f := fun x => ∑ q ∈ Q, ∑ y ∈ child R p x q,
    1 / (p : ℝ) * (1 / (q : ℝ)) * pay (two R X p q x y))
    (fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
      mul_nonneg (by positivity) (nonneg _)) hx)
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (show Q' ⊆ Q from filter_subset _ _)
    (fun _ _ _ => sum_nonneg fun _ _ => mul_nonneg (by positivity) (nonneg _)))
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right upper hd.le)
    (by positivity : 0 ≤ 1 / (p : ℝ))).trans ?_
  rw [sum_mul, mul_sum]
  apply sum_le_sum
  intro q hq
  obtain ⟨qmem, many⟩ := mem_filter.mp hq
  obtain ⟨prime', qlo, qhi⟩ := mem_band.mp qmem
  have ne : p ≠ q := by
    rintro rfl
    linarith only [qhi, plo, xp]
  have den : ∀ j ∈ S, 0 < j.1 ∧ j.1 < q := by
    intro j hj
    obtain ⟨pos, le⟩ := cand.den j hj
    refine ⟨pos, Nat.cast_lt.mp (le.trans_lt ?_)⟩
    exact (lt_log_iff_exp_lt (by exact_mod_cast prime'.pos)).mp (by linarith only [qlo, xp])
  rw [← full q prime'] at many
  rw [← mul_assoc, ← mul_sum]
  exact mul_le_mul_of_nonneg_left
    (colour_sum X prime prime' ne den (unique_agreement good x) many pay nonneg
      (gain p pmem x hx q qmem)) (by positivity)

end RootSieve.Signed.Node
