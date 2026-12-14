import RunGeometry

namespace RootSieve.Signed.Window
open Real Polynomial Node

variable {f : ℤ[X]} {level : ℕ → ℝ} {U V : ℝ} {X : ℕ} {R : Table} {t : Window}

private theorem restart_top {z : Node} (valid : Valid f X (level X) z)
    (big : 16 ≤ level X) (endpt : z.stopped) : log z.restart / 3 ≤ z.v := by
  linarith only [(valid.restart_bounds big).2.1, endpt.2.2]

theorem run_small (s : Scale level U V) (full : Full f R) (vx : V ≤ log X)
    (mem : t ∈ run level U X R) : smallerFactors t.d (log X / 3) := by
  induction X using Nat.strong_induction_on generalizing R t with
  | ind X ih =>
    by_cases active : 2 * U < log X
    · obtain ⟨big, _, fits⟩ := s.bounds X active
      rw [step full big fits active] at mem
      obtain ⟨z, hz, rest⟩ := List.mem_flatMap.mp mem
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp rest
      obtain ⟨valid, endpt⟩ := (valid_root full (by linarith : 0 < level X) fits).leaf hz
      have small := ih _ (valid.restart_shrink big endpt).2.2 valid.full
        (s.lower active valid endpt) hu
      obtain ⟨k, eq, hk⟩ := leaf_suffix hz (small.mono (restart_top valid big endpt))
      change z.d * u.d = 1 * k at eq
      rw [one_mul] at eq
      change smallerFactors (z.d * u.d) _
      rw [eq]
      exact hk
    · rw [stop (le_of_not_gt active), List.mem_singleton] at mem
      subst t
      exact smaller_one _

private theorem run_pairwise (s : Scale level U V) (full : Full f R) (vx : V ≤ log X) :
    (run level U X R).Pairwise fun t u => (t.d, t.r) ≠ (u.d, u.r) := by
  induction X using Nat.strong_induction_on generalizing R with
  | ind X ih =>
    by_cases active : 2 * U < log X
    swap
    · rw [stop (le_of_not_gt active)]
      simp
    obtain ⟨big, _, fits⟩ := s.bounds X active
    have init := valid_root full (by linarith : 0 < level X) fits
    rw [step full big fits active]
    refine List.pairwise_flatMap.mpr ⟨?_, ?_⟩
    · intro z hz
      obtain ⟨valid, endpt⟩ := init.leaf hz
      have pair := ih _ (valid.restart_shrink big endpt).2.2 valid.full
        (s.lower active valid endpt)
      apply List.pairwise_map.mpr
      refine pair.imp fun {t u} ne eq => ne ?_
      obtain ⟨d, r⟩ := Prod.mk.inj eq
      exact Prod.ext (Nat.mul_left_cancel valid.dpos d)
        (Nat.mul_left_cancel valid.dpos (Nat.add_left_cancel r))
    · have small {z : Node} (hz : z ∈ leaves (level X) (root X R))
          {t : Window} (ht : t ∈ run level U z.restart z.R) : smallerFactors t.d z.v := by
        obtain ⟨valid, endpt⟩ := init.leaf hz
        exact (run_small s valid.full (s.lower active valid endpt) ht).mono
          (restart_top valid big endpt)
      have branches := leaves_pairwise (level X) (n := root X R) Nat.zero_lt_one
      apply branches.imp_of_mem
      intro z z' hz hz' ne t ht u hu eq
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp ht
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hu
      obtain ⟨d, r⟩ := Prod.mk.inj eq
      obtain ⟨same, _, _⟩ := decode_leaf (n := root X R) (u := a.r) (u' := c.r)
        Nat.zero_lt_one hz hz' (small hz ha) (small hz' hc) d r
      exact ne (congrArg (fun n : Node => (n.d, n.r)) same)

theorem run_nodup (s : Scale level U V) (full : Full f R) (vx : V ≤ log X) :
    ((run level U X R).map fun t => (t.d, t.r)).Nodup :=
  List.nodup_iff_pairwise_ne.mpr (List.pairwise_map.mpr (run_pairwise s full vx))

end RootSieve.Signed.Window
