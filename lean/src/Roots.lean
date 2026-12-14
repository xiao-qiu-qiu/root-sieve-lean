import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Field.ZMod
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace RootSieve
open Polynomial

def NoFixedPrime (f : ℤ[X]) : Prop :=
  ∀ p : ℕ, p.Prime → ∃ n : ℤ, ¬ (p : ℤ) ∣ f.eval n

noncomputable def rootsAt (f : ℤ[X]) (p : ℕ) : Finset (ZMod p) := by
  classical
  exact if hp : p.Prime then
    letI : Fact p.Prime := ⟨hp⟩
    Finset.univ.filter fun x => (f.map (Int.castRingHom (ZMod p))).eval x = 0
  else ∅

theorem mem_rootsAt (f : ℤ[X]) {p : ℕ} (hp : p.Prime) (x : ZMod p) :
    x ∈ rootsAt f p ↔ (f.map (Int.castRingHom (ZMod p))).eval x = 0 := by
  simp [rootsAt, hp]

theorem cast_mem_rootsAt (f : ℤ[X]) {p : ℕ} (hp : p.Prime) (n : ℤ) :
    (n : ZMod p) ∈ rootsAt f p ↔ (p : ℤ) ∣ f.eval n := by
  rw [mem_rootsAt f hp, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact iff_of_eq (congrArg (· = 0) (eval_map_apply (p := f) (f := Int.castRingHom (ZMod p)) n))

theorem local_bounds {f : ℤ[X]} (hf : NoFixedPrime f) {p : ℕ} (hp : p.Prime) :
    (rootsAt f p).card ≤ f.natDegree ∧ (rootsAt f p).card < p := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨n, hn⟩ := hf p hp
  have miss := mt (cast_mem_rootsAt f hp n).mp hn
  have nz : f.map (Int.castRingHom (ZMod p)) ≠ 0 := by
    intro h
    exact miss ((mem_rootsAt f hp _).mpr (by simp [h]))
  constructor
  · have sub : rootsAt f p ⊆ (f.map (Int.castRingHom (ZMod p))).roots.toFinset := by
      intro x hx
      rw [Multiset.mem_toFinset, Polynomial.mem_roots nz]
      exact (mem_rootsAt f hp x).mp hx
    exact (Finset.card_le_card sub).trans ((Multiset.toFinset_card_le _).trans
      ((Polynomial.card_roots' _).trans natDegree_map_le))
  · have sub : rootsAt f p ⊂ Finset.univ :=
      ⟨Finset.subset_univ _, fun h => miss (h (Finset.mem_univ _))⟩
    simpa [ZMod.card] using Finset.card_lt_card sub

def lengths (f : ℤ[X]) (k : ℕ) : Set ℕ :=
  {m | ∃ (P : Finset ℕ) (R : ∀ p : ℕ, Finset (ZMod p)) (a : ℤ), P.card ≤ k ∧
    (∀ p ∈ P, Nat.Prime p ∧ (R p).card ≤ (rootsAt f p).card) ∧
    ∀ i : ℕ, i < m → ∃ p ∈ P, ((a + (i : ℤ) : ℤ) : ZMod p) ∈ R p}

noncomputable def H (f : ℤ[X]) (k : ℕ) : ℕ := sSup (lengths f k)

def Saving (f : ℤ[X]) : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ k : ℕ, 3 ≤ k →
    (H f k : ℝ) ≤ C * k ^ 2 * Real.exp (-c * Real.log (Real.log k) ^ 2)

def PolynomialGoal : Prop :=
  ∀ f : ℤ[X], Irreducible (f.map (Int.castRingHom ℚ)) → 2 ≤ f.natDegree →
    NoFixedPrime f → Saving f

end RootSieve
