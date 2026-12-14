import SubsetRounding
import Intersection
import Bonferroni
import Mathlib.NumberTheory.PrimeCounting

namespace RootSieve.Signed
open Finset Real Polynomial

noncomputable def density (f : ℤ[X]) (p : ℕ) := ((rootsAt f p).card : ℝ) / p

noncomputable def productBelow (f : ℤ[X]) (u : ℝ) :=
  ∏ p ∈ Nat.primesBelow ⌈exp u⌉₊, (1 - density f p)

theorem small_sieve {f : ℤ[X]} (hf : NoFixedPrime f) {R : Table} (full : Full f R)
    (m : ℕ) {u : ℝ} (hu : 0 ≤ u) {j : ℕ} (hj : 1 ≤ j) :
    |(count R m u : ℝ) - m * productBelow f u| ≤
      exp (j * u) * ((f.natDegree : ℝ) + 1) ^ j +
        2 * m * (100 : ℝ)⁻¹ ^ j * exp (100 * ∑ p ∈ Nat.primesBelow ⌈exp u⌉₊, density f p) := by
  classical
  let P := Nat.primesBelow ⌈exp u⌉₊
  let w (p : ℕ) := ((R p).card : ℝ)
  have prime (p : ℕ) (hp : p ∈ P) := Nat.prime_of_mem_primesBelow hp
  have prob (p : ℕ) (hp : p ∈ P) : 0 ≤ density f p ∧ density f p ≤ 1 := by
    have pp := prime p hp
    unfold density
    exact ⟨by positivity, (div_le_one (by exact_mod_cast pp.pos)).mpr
      (Nat.cast_le.mpr (local_bounds hf pp).2.le)⟩
  have inter (S : Finset ℕ) (hs : S ⊆ P) :
      |(((range m).filter fun i => ∀ p ∈ S, hit R 0 p i).card : ℝ) -
        (range m).card * ∏ p ∈ S, density f p| ≤ ∏ p ∈ S, w p := by
    have eq : (∏ p ∈ S, density f p) = ∏ p ∈ S, (R p).card / (p : ℝ) := by
      exact prod_congr rfl fun p h => by rw [density, full p (prime p (hs h))]
    rw [eq, card_range]
    exact intersection R S m fun p h => prime p (hs h)
  have bon := bonferroni P (range m) (hit R 0) (density f) w hj prob
    (fun _ _ => Nat.cast_nonneg _) inter
  have eq : ((range m).filter fun i => ∀ p ∈ P, ¬ hit R 0 p i) = sift R m ⌈exp u⌉₊ := by
    ext i
    simp only [P, sift, mem_filter, Nat.mem_primesBelow]
    exact and_congr_right fun _ => forall_congr' fun _ => by tauto
  rw [eq, card_range] at bon
  apply bon.trans
  apply add_le_add_left
  apply subset_rounding P w j (by simp) hu
  · intro p hp
    have pp := prime p hp
    exact ⟨pp, (log_le_iff_le_exp (by exact_mod_cast pp.pos)).mpr
      (Nat.lt_ceil.mp (Nat.lt_of_mem_primesBelow hp)).le⟩
  · intro p hp
    have pp := prime p hp
    unfold w
    rw [full p pp]
    exact ⟨Nat.cast_nonneg _, (Nat.cast_le.mpr (local_bounds hf pp).1).trans
      (le_add_of_nonneg_right zero_le_one)⟩

end RootSieve.Signed
