import Roots
import Quadratic
import FiniteCover
import Mathlib.Order.ConditionallyCompleteLattice.Finset

namespace RootSieve
open Polynomial Real

theorem greatest {f : ℤ[X]} (hf : NoFixedPrime f) (k : ℕ) :
    IsGreatest (lengths f k) (H f k) := by
  have ne : (lengths f k).Nonempty :=
    ⟨0, ∅, fun _ => ∅, 0, by simp, by simp, by simp⟩
  obtain ⟨M, hM⟩ := finite_cover f.natDegree k
  apply ne.isGreatest_csSup
  apply (Set.finite_Iic M).subset
  rintro m ⟨P, R, a, hk, hR, hc⟩
  apply hM P R a m hk _ hc
  intro p hp
  obtain ⟨prime, bound⟩ := hR p hp
  obtain ⟨deg, lt⟩ := local_bounds hf prime
  exact ⟨prime, bound.trans deg, bound.trans_lt lt⟩

theorem actual_le {f : ℤ[X]} (hf : NoFixedPrime f) {k m : ℕ} (P : Finset ℕ)
    (a : ℤ) (hk : P.card ≤ k) (hp : ∀ p ∈ P, Nat.Prime p)
    (hc : ∀ i : ℕ, i < m → ∃ p ∈ P, (p : ℤ) ∣ f.eval (a + i)) : m ≤ H f k := by
  apply (greatest hf k).2
  refine ⟨P, rootsAt f, a, hk, fun p h => ⟨hp p h, le_rfl⟩, ?_⟩
  intro i hi
  obtain ⟨p, h, hd⟩ := hc i hi
  exact ⟨p, h, (cast_mem_rootsAt f (hp p h) _).mpr hd⟩

theorem quadratic_local (p : ℕ) (hp : p.Prime) :
    (rootsAt (X ^ 2 + 1) p).card = if p = 2 then 1 else if p % 4 = 1 then 2 else 0 := by
  let : Fact p.Prime := ⟨hp⟩
  rw [← quad_root_count p, ← Set.ncard_coe_finset]
  congr 1
  ext x
  simp [mem_rootsAt _ hp]

theorem quadratic_admissible : NoFixedPrime (X ^ 2 + 1) := by
  intro p hp
  refine ⟨0, ?_⟩
  simp only [eval_add, eval_pow, eval_X, eval_one, zero_pow (by decide : 2 ≠ 0), zero_add]
  exact_mod_cast hp.not_dvd_one

theorem quadratic_of_general (h : PolynomialGoal) : Saving (X ^ 2 + 1) := by
  apply h _ _ _ quadratic_admissible
  · simpa using quad_irreducible
  · rw [← C_1, natDegree_X_pow_add_C]

theorem saving_of_eventual {f : ℤ[X]} (hf : NoFixedPrime f) {c : ℝ} (hc : 0 < c)
    (K : ℕ) (bound : ∀ k : ℕ, K ≤ k → ∀ m ∈ lengths f k,
      (m : ℝ) ≤ (k : ℝ) ^ 2 * exp (-c * log (log k) ^ 2)) : Saving f := by
  let w (k : ℕ) := (k : ℝ) ^ 2 * exp (-c * log (log k) ^ 2)
  obtain ⟨C, hC⟩ := ((Set.finite_Iio K).image (fun k => (H f k : ℝ) / w k)).bddAbove
  refine ⟨c, max 1 C, hc, lt_of_lt_of_le zero_lt_one (le_max_left ..), ?_⟩
  intro k hk
  rw [mul_assoc]
  have pos : 0 < w k := mul_pos (pow_pos (by exact_mod_cast (show 0 < k by omega)) _) (exp_pos _)
  apply (div_le_iff₀ pos).mp
  by_cases h : k < K
  · exact (hC (Set.mem_image_of_mem _ h)).trans (le_max_right ..)
  · apply le_trans _ (le_max_left ..)
    exact (div_le_one pos).mpr (bound k (le_of_not_gt h) _ (greatest hf k).1)

end RootSieve
