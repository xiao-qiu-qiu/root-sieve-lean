import Mathlib.Data.Nat.Squarefree
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

namespace RootSieve
open Finset Real Filter
open scoped Topology

noncomputable def logPrimitive (w : ℕ → ℝ) (t : ℝ) :=
  ∑ d ∈ (Icc 1 ⌊exp t⌋₊).filter Squarefree, (∏ p ∈ d.primeFactors, w p) * (t - log d)

theorem primitive_continuous (w : ℕ → ℝ) : Continuous (logPrimitive w) := by
  rw [continuous_iff_continuousAt]
  intro t
  let N := ⌊exp t⌋₊ + 1
  let F (s : ℝ) := ∑ d ∈ (Icc 1 N).filter Squarefree,
    (∏ p ∈ d.primeFactors, w p) * max (s - log d) 0
  have eq : logPrimitive w =ᶠ[𝓝 t] F := by
    filter_upwards [continuous_exp.continuousAt.eventually (gt_mem_nhds
      (show exp t < (N : ℝ) by unfold N; push_cast; exact Nat.lt_floor_add_one _))] with s hs
    have sub : (Icc 1 ⌊exp s⌋₊).filter Squarefree ⊆ (Icc 1 N).filter Squarefree :=
      filter_subset_filter _ (Icc_subset_Icc_right (Nat.floor_le_of_le hs.le))
    unfold logPrimitive F
    apply sum_congr_of_eq_on_inter
    · intro d hd miss
      exact (miss (sub hd)).elim
    · intro d h miss
      obtain ⟨hi, sq⟩ := mem_filter.mp h
      have dp := (mem_Icc.mp hi).1
      have lt : exp s < (d : ℝ) := by
        by_contra! le
        exact miss (mem_filter.mpr ⟨mem_Icc.mpr ⟨dp, Nat.le_floor le⟩, sq⟩)
      rw [max_eq_right (sub_nonpos.mpr ((le_log_iff_exp_le (by positivity)).mpr lt.le)),
        mul_zero]
    · intro d hd _
      have l := mem_Icc.mp (mem_filter.mp hd).1
      have dp : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d from l.1)
      have le := (Real.log_le_iff_le_exp dp).mpr ((Nat.le_floor_iff (exp_pos s).le).mp l.2)
      rw [max_eq_left (sub_nonneg.mpr le)]
  exact (show ContinuousAt F t by unfold F; fun_prop).congr eq.symm

theorem primitive_right (w : ℕ → ℝ) (t : ℝ) :
    HasDerivWithinAt (logPrimitive w)
      (∑ d ∈ (Icc 1 ⌊exp t⌋₊).filter Squarefree, ∏ p ∈ d.primeFactors, w p) (Set.Ici t) t := by
  let F (s : ℝ) := ∑ d ∈ (Icc 1 ⌊exp t⌋₊).filter Squarefree,
    (∏ p ∈ d.primeFactors, w p) * (s - log d)
  have der : HasDerivAt F (∑ d ∈ (Icc 1 ⌊exp t⌋₊).filter Squarefree,
      ∏ p ∈ d.primeFactors, w p) t := by
    apply HasDerivAt.fun_sum
    intro d _
    simpa using ((hasDerivAt_id' t).sub_const (log d)).const_mul (∏ p ∈ d.primeFactors, w p)
  refine der.hasDerivWithinAt.congr_of_eventuallyEq ?_ rfl
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (continuous_exp.continuousAt.eventually (gt_mem_nhds (Nat.lt_floor_add_one (exp t))))] with s h hs
  have eq : ⌊exp s⌋₊ = ⌊exp t⌋₊ := Nat.floor_eq_iff (exp_pos s).le |>.mpr
    ⟨(Nat.floor_le (exp_pos t).le).trans (exp_le_exp.mpr h), hs⟩
  unfold logPrimitive F
  rw [eq]

end RootSieve
