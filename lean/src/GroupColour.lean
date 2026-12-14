import SquareCRT

namespace RootSieve.Square
open Finset
open scoped Classical
noncomputable section

abbrev Palette := (p : ℕ) → ZMod p

def restrict (τ : Palette) (s : Finset ℕ) : Colour s := fun p _ => τ p

private def extend {P : Finset ℕ} (τ : Colour P) : Palette :=
  fun p => if hp : p ∈ P then τ p hp else 0

private theorem colour_average (R : Table) {s P : Finset ℕ} (sub : s ⊆ P)
    (v : Colour s → ℝ) :
    (∑ τ ∈ colours R P, ((colours R s).card : ℝ) * v (restrict (extend τ) s)) =
      ((colours R P).card : ℝ) * ∑ σ ∈ colours R s, v σ := by
  let splitTable (τ : Colour P) : Colour s × Colour (P \ s) :=
    (restrict (extend τ) s, restrict (extend τ) (P \ s))
  let merge (x : Colour s × Colour (P \ s)) : Colour P :=
    fun p hp => if h : p ∈ s then x.1 p h else x.2 p (mem_sdiff.mpr ⟨hp,h⟩)
  have partition : (∑ τ ∈ colours R P, v (restrict (extend τ) s)) =
      ∑ x ∈ (colours R s ×ˢ colours R (P \ s)), v x.1 := by
    refine sum_bij' (fun τ _ => splitTable τ) (fun x _ => merge x) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
    · intro τ hτ
      have mem {t : Finset ℕ} (ht : t ⊆ P) : restrict (extend τ) t ∈ colours R t := by
        apply mem_pi.mpr
        intro p hp
        simpa only [restrict, extend, dite_eq_left (ht hp)] using mem_pi.mp hτ p (ht hp)
      exact mem_product.mpr ⟨mem sub, mem sdiff_subset⟩
    · intro x hx
      obtain ⟨left, right⟩ := mem_product.mp hx
      apply mem_pi.mpr
      intro p hp
      unfold merge
      split
      · exact mem_pi.mp left p ‹_›
      · exact mem_pi.mp right p _
    · intro τ _
      funext p hp
      simp [merge, splitTable, restrict, extend, hp]
    · intro x _
      apply Prod.ext
      · funext p hp
        simp [merge, splitTable, restrict, extend, hp, sub hp]
      · funext p hp
        simp [merge, splitTable, restrict, extend, (mem_sdiff.mp hp).1, (mem_sdiff.mp hp).2]
  have card : (colours R P).card = (colours R (P \ s)).card * (colours R s).card := by
    simp only [colours_card, prod_sdiff sub]
  rw [← mul_sum, partition, sum_product, card, Nat.cast_mul]
  simp only [sum_const, nsmul_eq_mul, ← mul_sum]
  ring

/-- One colour at each prime, chosen jointly across every modulus and tested fibre. -/
theorem select_colours (R : Table) (T : Finset (Finset ℕ))
    (valid : ∀ s ∈ T, (colours R s).Nonempty) (v : (s : Finset ℕ) → Colour s → ℝ) :
    ∃ τ : Palette, (∀ s ∈ T, restrict τ s ∈ colours R s) ∧
      (∑ s ∈ T, ∑ σ ∈ colours R s, v s σ) ≤
      ∑ s ∈ T, ((colours R s).card : ℝ) * v s (restrict τ s) := by
  let P := T.biUnion id
  have sub (s : Finset ℕ) (hs : s ∈ T) : s ⊆ P :=
    fun _ hp => mem_biUnion.mpr ⟨s, hs, hp⟩
  have ok : (colours R P).Nonempty := by
    rw [← card_pos, colours_card]
    apply prod_pos
    intro p hp
    obtain ⟨s, hs, hps⟩ := mem_biUnion.mp hp
    obtain ⟨σ, hσ⟩ := valid s hs
    exact card_pos.mpr ⟨σ p hps, mem_pi.mp hσ p hps⟩
  let total (τ : Colour P) := ∑ s ∈ T, ((colours R s).card : ℝ) * v s (restrict (extend τ) s)
  obtain ⟨τ, hτ, best⟩ := exists_max_image (colours R P) total ok
  refine ⟨extend τ, ?_, ?_⟩
  · intro s hs
    apply mem_pi.mpr
    intro p hp
    simpa only [restrict, extend, dite_eq_left (sub s hs hp)] using mem_pi.mp hτ p (sub s hs hp)
  have avg := sum_le_sum best
  unfold total at avg
  rw [sum_comm, sum_const, nsmul_eq_mul] at avg
  rw [sum_congr rfl (fun s hs => colour_average R (sub s hs) (v s)), ← mul_sum] at avg
  exact le_of_mul_le_mul_left avg (Nat.cast_pos.mpr (card_pos.mpr ok))

end
end RootSieve.Square
