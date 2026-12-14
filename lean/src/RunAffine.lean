import RunGeometry

namespace RootSieve.Signed.Window
open Real Finset Polynomial Node

variable {f : ℤ[X]} {level : ℕ → ℝ} {U V : ℝ} {X : ℕ} {R : Table} {t : Window}

structure RunAffine (X : ℕ) (R : Table) (t : Window) : Prop where
  squarefree : Squarefree t.d
  shrink : log t.X ≤ log X
  factors : ∀ p ∈ t.d.primeFactors, log t.X / 3 < log p ∧ log p < log X / 3
  hit : ∀ p ∈ t.d.primeFactors, (t.r : ZMod p) ∈ R p
  table : ∀ q : ℕ, t.d.Coprime q → t.R q = pull R t.r t.d q

private theorem coordinate_mem {d q r : ℕ} (cop : d.Coprime q) (y : ZMod q) :
    y ∈ pull R r d q ↔ (r : ZMod q) + d * y ∈ R q := by
  simp only [pull, ite_eq_left cop, mem_image, Int.cast_natCast]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [mul_left_comm, ZMod.coe_mul_inv_eq_one d cop, mul_one, add_sub_cancel]
    exact hx
  · intro hy
    exact ⟨_, hy, by rw [add_sub_cancel_left, mul_comm (d : ZMod q), mul_assoc,
      ZMod.coe_mul_inv_eq_one d cop, mul_one]⟩

private theorem RunAffine.extend {z : Node} (tail : RunAffine z.restart z.R t)
    (aff : Node.Affine X (level X) R z) (valid : Valid f X (level X) z)
    (stop : z.stopped) (big : 16 ≤ level X) (td : 0 < t.d) :
    RunAffine X R (Window.extend X z t) := by
  have rp : 0 < (z.restart : ℝ) := by
    have low := (valid.restart_shrink big stop).1
    have high : 0 < log z.restart := by
      linarith [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact zero_lt_one.trans ((log_pos_iff (Nat.cast_nonneg _)).mp high)
  have strict : log z.restart < z.h := by
    rw [log_lt_iff_lt_exp rp, ← Nat.lt_ceil]
    have pos := Nat.ceil_pos.mpr (exp_pos z.h)
    unfold restart
    omega
  have split (p : ℕ) (hp : p ∈ z.d.primeFactors) : log z.restart / 3 < log p := by
    linarith only [strict, stop.2.2, (aff.factors p hp).1]
  have cop : z.d.Coprime t.d := by
    apply (Nat.disjoint_primeFactors valid.dpos.ne' td.ne').mp
    exact disjoint_left.mpr fun p hp ht => (split p hp).not_ge (tail.factors p ht).2.le
  have factors : (Window.extend X z t).d.primeFactors = z.d.primeFactors ∪ t.d.primeFactors :=
    Nat.primeFactors_mul valid.dpos.ne' td.ne'
  have shrink := strict.le.trans valid.height_le
  refine ⟨(Nat.squarefree_mul cop).mpr ⟨aff.squarefree, tail.squarefree⟩,
    tail.shrink.trans shrink, ?_, ?_, ?_⟩
  · intro p hp
    rw [factors, mem_union] at hp
    rcases hp with first | later
    · exact ⟨by change log t.X / 3 < log p; linarith only [tail.shrink, split p first],
        (aff.factors p first).2.2⟩
    · exact ⟨(tail.factors p later).1, by linarith only [shrink, (tail.factors p later).2]⟩
  · intro p hp
    rw [factors, mem_union] at hp
    rcases hp with first | later
    · have zero : (z.d : ZMod p) = 0 :=
        (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.dvd_of_mem_primeFactors first)
      simpa only [Window.extend, Nat.cast_add, Nat.cast_mul, zero, zero_mul, add_zero]
        using aff.hit p first
    · have cp := cop.of_dvd_right (Nat.dvd_of_mem_primeFactors later)
      have hit := tail.hit p later
      rw [aff.table p cp, coordinate_mem cp] at hit
      simpa only [Window.extend, Nat.cast_add, Nat.cast_mul] using hit
  · intro q hq
    change (z.d * t.d).Coprime q at hq
    obtain ⟨zq, tq⟩ := Nat.coprime_mul_iff_left.mp hq
    ext y
    change y ∈ t.R q ↔ y ∈ pull R (↑(z.r + z.d * t.r)) (z.d * t.d) q
    rw [tail.table q tq, coordinate_mem tq, aff.table q zq, coordinate_mem zq,
      coordinate_mem hq, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, mul_add, ← mul_assoc, ← add_assoc]

theorem run_affine (s : Scale level U V) (full : Full f R) (vx : V ≤ log X)
    (mem : t ∈ run level U X R) : RunAffine X R t := by
  induction X using Nat.strong_induction_on generalizing R t with
  | ind X ih =>
    by_cases active : 2 * U < log X
    · obtain ⟨big, _, fits⟩ := s.bounds X active
      have bp : 0 < level X := by linarith
      rw [step full big fits active] at mem
      obtain ⟨z, hz, rem⟩ := List.mem_flatMap.mp mem
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp rem
      obtain ⟨vz, endpt⟩ := (valid_root full bp fits).leaf hz
      have lower := s.lower active vz endpt
      have tail := ih _ (vz.restart_shrink big endpt).2.2 vz.full lower hu
      have ud := (Nat.zero_le _).trans_lt (terminal s vz.full lower hu).reduced
      exact tail.extend (leaf_affine full bp fits hz) vz endpt big ud
    · rw [stop (le_of_not_gt active), List.mem_singleton] at mem
      subst t
      refine ⟨squarefree_one, le_rfl, ?_, ?_, ?_⟩
      · simp [start]
      · simp [start]
      · intro q hq
        ext y
        rw [coordinate_mem hq]
        simp [start]

end RootSieve.Signed.Window
