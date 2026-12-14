import JacobsthalShortVector
import JacobsthalDominant

open Finset
open scoped Classical
namespace RootSieve.Grid
open Jacobsthal.Grid

def small (X span : ℕ) (a : ℚ) : Prop :=
  a.den ≤ span ∧ a.num.natAbs ≤ 2 * span * X

def matchesPoint (span : ℕ) (a : ℚ) (p : Point) : Prop :=
  ∀ q : ℕ, q.Prime → span < q → q ∣ p.1 → a.num ≡ (a.den : ℤ) * p.2 [ZMOD q]

variable {X span : ℕ} {points : Finset Point}

private theorem single_centre (pos : 0 < span)
    (fits : ∀ p ∈ points, p.1 ≤ X ∧ p.2 ≤ X) (line : ℝ × ℝ) :
    ∃ a : ℚ, small X span a ∧
      (points.filter fun p => onGraph line p ∧ ¬ matchesPoint span a p).card ≤ X / span + 1 := by
  let part := points.filter (onGraph line)
  let slot (p : Point) := major line p / span
  by_cases sparse : Set.InjOn slot (part : Set Point)
  · refine ⟨0, ⟨by simpa using (show 1 ≤ span from pos), by simp⟩, ?_⟩
    refine le_trans (card_le_card (show _ ⊆ part from fun p hp =>
      mem_filter.mpr ⟨(mem_filter.mp hp).1, (mem_filter.mp hp).2.1⟩)) ?_
    rw [← card_range (X / span + 1)]
    apply card_le_card_of_injOn slot _ sparse
    intro p hp
    obtain ⟨lo, hi⟩ := fits p (mem_filter.mp hp).1
    have bound : major line p ≤ X := by unfold major; split <;> assumption
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right bound))
  have pair {p q : Point} (hp : p ∈ part) (hq : q ∈ part) (lt : p.1 < q.1)
      (eq : slot p = slot q) : ∃ a : ℚ, small X span a ∧
        ∀ r : Point, onGraph line r → matchesPoint span a r := by
    obtain ⟨pp, l⟩ := mem_filter.mp hp
    have r := (mem_filter.mp hq).2
    obtain ⟨h, v⟩ := major_close pos l r eq
    obtain ⟨a, d, n, all⟩ := short_vector l r lt (fits p pp).2 (fits p pp).1 h v
    exact ⟨a, ⟨d, n⟩, all⟩
  have rich : ∃ a : ℚ, small X span a ∧ ∀ r : Point, onGraph line r → matchesPoint span a r := by
    by_contra none
    apply sparse
    intro p hp q hq eq
    rcases lt_trichotomy p.1 q.1 with lt | same | gt
    · exact (none (pair hp hq lt eq)).elim
    · have h := (mem_filter.mp hp).2
      have k := (mem_filter.mp hq).2
      unfold onGraph at h k
      rw [same] at h
      exact Prod.ext same (Nat.cast_injective (R := ℝ) (h.trans k.symm))
    exact (none (pair hq hp gt eq.symm)).elim
  obtain ⟨a, ha, hits⟩ := rich
  refine ⟨a, ha, ?_⟩
  have empty : (points.filter fun p => onGraph line p ∧ ¬ matchesPoint span a p) = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun p hp => ?_
    obtain ⟨_, h, miss⟩ := mem_filter.mp hp
    exact miss (hits p h)
  rw [empty, card_empty]
  exact Nat.zero_le _

theorem centres (pos : 0 < span) (fits : ∀ p ∈ points, p.1 ≤ X ∧ p.2 ≤ X)
    {size loss : ℕ} (cover : Covers points size loss) :
    ∃ (pool : Finset ℚ) (bad : Finset Point), pool.card ≤ size ∧
      (∀ a ∈ pool, small X span a) ∧ bad.card ≤ loss + size * (X / span + 1) ∧
      ∀ p ∈ points, p ∈ bad ∨ ∃ a ∈ pool, matchesPoint span a p := by
  obtain ⟨lines, bad, short, few, hit⟩ := cover
  choose centre bounded sparse using single_centre pos fits
  let misses (l : ℝ × ℝ) := points.filter fun p => onGraph l p ∧ ¬ matchesPoint span (centre l) p
  refine ⟨lines.image centre, bad ∪ lines.biUnion misses, card_image_le.trans short, ?_, ?_, ?_⟩
  · intro a ha
    obtain ⟨l, _, rfl⟩ := mem_image.mp ha
    exact bounded l
  · exact (card_union_le _ _).trans (Nat.add_le_add few
      ((card_biUnion_le_card_mul _ _ _ (fun l _ => sparse l)).trans (Nat.mul_le_mul_right _ short)))
  intro p hp
  rcases hit p hp with ex | ⟨l, hl, line⟩
  · exact Or.inl (mem_union_left _ ex)
  by_cases found : matchesPoint span (centre l) p
  · exact Or.inr ⟨_, mem_image_of_mem _ hl, found⟩
  exact Or.inl (mem_union_right _ (mem_biUnion.mpr ⟨l, hl, mem_filter.mpr ⟨hp, line, found⟩⟩))

end RootSieve.Grid
