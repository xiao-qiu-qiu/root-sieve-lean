import JacobsthalDecompose

open Finset
open scoped Classical

namespace RootSieve.Grid
open Jacobsthal.Grid Jacobsthal.Cartesian

/-- Enumerate each vertical fibre separately. Entries of the same rank form a graph. -/
theorem layers (points : Finset Point) {count : ℕ}
    (width : ∀ x : ℕ, (points.filter fun p => p.1 = x).card ≤ count) :
    ∃ part : ℕ → Finset Point, (∀ i, part i ⊆ points) ∧
      (∀ i, Set.InjOn Prod.fst (part i : Set Point)) ∧
      ∀ p ∈ points, ∃ i ∈ range count, p ∈ part i := by
  let fibre (x : ℕ) := points.filter fun p => p.1 = x
  let read (x i : ℕ) : Point :=
    if h : i < Fintype.card ↥(fibre x) then
      ((Fintype.equivFin ↥(fibre x)).symm ⟨i, h⟩).val
    else (0, 0)
  let part (i : ℕ) := points.filter fun p => p = read p.1 i
  refine ⟨part, fun _ => filter_subset _ _, ?_, ?_⟩
  · intro i p hp q hq eq
    exact (mem_filter.mp hp).2.trans ((congrArg (fun x => read x i) eq).trans
      (mem_filter.mp hq).2.symm)
  intro p hp
  let v : ↥(fibre p.1) := ⟨p, mem_filter.mpr ⟨hp, rfl⟩⟩
  let j := Fintype.equivFin ↥(fibre p.1) v
  have small : Fintype.card ↥(fibre p.1) ≤ count := by
    rw [Fintype.card_coe]
    exact width _
  refine ⟨j.val, mem_range.mpr (j.isLt.trans_le small), mem_filter.mpr ⟨hp, ?_⟩⟩
  unfold read
  rw [dite_eq_left j.isLt]
  exact congrArg Subtype.val ((Fintype.equivFin ↥(fibre p.1)).symm_apply_apply v).symm

theorem layered_cover {step length limit count : ℕ} (positive : 0 < step)
    (curves : Finset (Curve limit)) (points : Finset Point)
    (width : ∀ x : ℕ, (points.filter fun p => p.1 = x).card ≤ count)
    (bounded : ∀ p ∈ points, p.1 < length * step ∧ p.2 < length * step)
    (hit : ∀ p ∈ points, ∃ curve ∈ curves, curve.through p.1 p.2) :
    Covers points (count * curves.card * (2 * limit))
      (count * curves.card * (2 * limit * errorBudget limit step length)) := by
  obtain ⟨part, sub, unique, cover⟩ := layers points width
  rw [Nat.mul_assoc count curves.card, Nat.mul_assoc count curves.card]
  exact combine (range count) (card_range count).le part cover fun i _ =>
    curve_cover positive curves (part i) (unique i)
      (fun p hp => bounded p (sub i hp)) (fun p hp => hit p (sub i hp))

end RootSieve.Grid
