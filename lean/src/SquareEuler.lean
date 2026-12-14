import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

namespace RootSieve
open Finset Real Filter
open scoped Topology

theorem square_euler (w : ℕ → ℝ) (s : ℝ) (hw : ∀ p : ℕ, 0 ≤ w p)
    (hs : Summable (fun n : ℕ => if Squarefree n then
      (∏ p ∈ n.primeFactors, w p) * exp (-s * log n) else 0)) :
    Tendsto (fun N : ℕ => ∏ p ∈ Nat.primesBelow N, (1 + w p * exp (-s * log p)))
      atTop (𝓝 (∑' n : ℕ, if Squarefree n then
        (∏ p ∈ n.primeFactors, w p) * exp (-s * log n) else 0)) := by
  let f (n : ℕ) := if Squarefree n then (∏ p ∈ n.primeFactors, w p) * exp (-s * log n) else 0
  let D (S : Finset ℕ) := ∏ p ∈ S, p
  let T (N : ℕ) := (Nat.primesBelow N).powerset.image D
  have nonneg (n : ℕ) : 0 ≤ f n := by
    unfold f
    split
    · exact mul_nonneg (prod_nonneg fun p _ => hw p) (exp_pos _).le
    · exact le_rfl
  have expand (N : ℕ) : (∏ p ∈ Nat.primesBelow N, (1 + w p * exp (-s * log p))) =
      ∑ n ∈ T N, f n := by
    have prime {S : Finset ℕ} (h : S ∈ (Nat.primesBelow N).powerset) : ∀ p ∈ S, Nat.Prime p :=
      fun p hp => Nat.prime_of_mem_primesBelow (mem_powerset.mp h hp)
    have recover {S : Finset ℕ} (h : S ∈ (Nat.primesBelow N).powerset) :
        (D S).primeFactors = S := Nat.primeFactors_prod (prime h)
    have inj : Set.InjOn D (Nat.primesBelow N).powerset := by
      intro S hS U hU e
      exact (recover hS).symm.trans ((congrArg Nat.primeFactors e).trans (recover hU))
    unfold T
    rw [prod_one_add, sum_image inj]
    refine sum_congr rfl fun S hS => ?_
    have square : Squarefree (D S) := by
      have h := Nat.squarefree_prod_primeFactors (D S)
      rw [recover hS] at h
      exact h
    unfold f
    rw [ite_eq_left square, recover hS, prod_mul_distrib]
    unfold D
    rw [Nat.cast_prod, log_prod (fun p hp => Nat.cast_ne_zero.mpr (prime hS p hp).ne_zero),
      mul_sum, exp_sum]
  change Summable f at hs
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hs.hasSum.tendsto_sum_nat
    (tendsto_const_nhds (x := ∑' n, f n)) ?_ ?_
  · intro N
    dsimp only
    rw [expand]
    have sub : (range N).filter Squarefree ⊆ T N := by
      intro n hn
      obtain ⟨hlt, hsq⟩ := mem_filter.mp hn
      refine mem_image.mpr ⟨n.primeFactors, mem_powerset.mpr ?_,
        Nat.prod_primeFactors_of_squarefree hsq⟩
      intro p hp
      exact Nat.mem_primesBelow.mpr ⟨(Nat.le_of_dvd (Nat.pos_of_ne_zero hsq.ne_zero)
        (Nat.dvd_of_mem_primeFactors hp)).trans_lt (mem_range.mp hlt), Nat.prime_of_mem_primeFactors hp⟩
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg sub (fun n _ _ => nonneg n))
    rw [sum_filter]
    exact sum_le_sum fun n _ => by by_cases hn : Squarefree n <;> simp [f, hn]
  · intro N
    dsimp only
    rw [expand]
    exact hs.sum_le_tsum (T N) (fun n _ => nonneg n)

end RootSieve
