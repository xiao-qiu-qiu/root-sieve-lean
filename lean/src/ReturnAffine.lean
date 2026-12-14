import ReturnFlow

namespace RootSieve.Signed.Node
open Real Finset Polynomial

variable {f : ℤ[X]} {X : ℕ} {b : ℝ} {R : Table} {n z : Node}

/-- The accumulated map sends the current coordinate y to r + d*y at the root. -/
structure Affine (X : ℕ) (b : ℝ) (R : Table) (n : Node) : Prop where
  squarefree : Squarefree n.d
  top : n.v ≤ log X / 3
  factors : ∀ p ∈ n.d.primeFactors, n.v ≤ log p ∧ b ≤ log p ∧ log p < log X / 3
  hit : ∀ p ∈ n.d.primeFactors, (n.r : ZMod p) ∈ R p
  table : ∀ q : ℕ, n.d.Coprime q → n.R q = pull R n.r n.d q

private theorem pull_mem {d q r : ℕ} (cop : d.Coprime q) (y : ZMod q) :
    y ∈ pull R r d q ↔ (r : ZMod q) + d * y ∈ R q := by
  simp only [pull, ite_eq_left cop, mem_image, Int.cast_natCast]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [mul_left_comm, ZMod.coe_mul_inv_eq_one d cop, mul_one, add_sub_cancel]
    exact hx
  · intro hy
    exact ⟨_, hy, by rw [add_sub_cancel_left, mul_comm (d : ZMod q), mul_assoc,
      ZMod.coe_mul_inv_eq_one d cop, mul_one]⟩

theorem affine_root (X : ℕ) (b : ℝ) (R : Table) : Affine X b R (root X R) := by
  refine ⟨squarefree_one, le_rfl, ?_, ?_, ?_⟩
  · simp [root]
  · simp [root]
  · intro q hq
    ext y
    rw [pull_mem hq]
    simp [root]

theorem Affine.next (aff : Affine X b R n) (dp : 0 < n.d)
    {p : ℕ} (mem : p ∈ band b n.v) {x : ZMod p} (hx : x ∈ n.R p) :
    Affine X b R (n.next p x) := by
  obtain ⟨prime, lo, hi⟩ := mem_band.mp mem
  have cop : n.d.Coprime p := by
    apply Nat.Coprime.symm
    apply prime.coprime_iff_not_dvd.mpr
    intro dvd
    exact hi.not_ge (aff.factors p (prime.mem_primeFactors dvd dp.ne')).1
  have factors : (n.next p x).d.primeFactors = n.d.primeFactors ∪ {p} := by
    rw [Node.next, Nat.primeFactors_mul dp.ne' prime.ne_zero, prime.primeFactors]
  refine ⟨(Nat.squarefree_mul cop).mpr ⟨aff.squarefree, prime.squarefree⟩,
    hi.le.trans aff.top, ?_, ?_, ?_⟩
  · intro q hq
    rw [factors, mem_union, mem_singleton] at hq
    rcases hq with old | rfl
    · exact ⟨hi.le.trans (aff.factors q old).1, (aff.factors q old).2⟩
    · exact ⟨le_rfl, lo, hi.trans_le aff.top⟩
  · intro q hq
    rw [factors, mem_union, mem_singleton] at hq
    rcases hq with old | new
    · have zero : (n.d : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr
        (Nat.dvd_of_mem_primeFactors old)
      simpa only [Node.next, Nat.cast_add, Nat.cast_mul, zero, zero_mul, add_zero] using aff.hit q old
    · subst q
      rw [aff.table p cop, pull_mem cop] at hx
      let : NeZero p := ⟨prime.ne_zero⟩
      simpa only [Node.next, Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val] using hx
  · intro q hq
    change (n.d * p).Coprime q at hq
    obtain ⟨dq, pq⟩ := Nat.coprime_mul_iff_left.mp hq
    ext y
    change y ∈ pull n.R x.val p q ↔ y ∈ pull R (↑(n.r + n.d * x.val)) (n.d * p) q
    rw [pull_mem pq, aff.table q dq, pull_mem dq, pull_mem hq, Nat.cast_add, Nat.cast_mul,
      Nat.cast_mul, mul_add, ← mul_assoc, ← add_assoc]

theorem Affine.leaf (aff : Affine X b R n) (valid : Valid f X b n) (mem : z ∈ leaves b n) :
    Affine X b R z := by
  induction n using (measure rank).wf.induction with
  | h n ih =>
    rw [leaves] at mem
    split at mem
    · rw [List.mem_singleton] at mem
      exact mem.symm ▸ aff
    · rename_i active
      obtain ⟨p, _, inside⟩ := List.mem_flatMap.mp mem
      obtain ⟨x, hx, hz⟩ := List.mem_flatMap.mp inside
      exact ih _ (rank_drop p.property x)
        (aff.next valid.dpos p.property (Finset.mem_toList.mp hx)) (valid.next active p.property x) hz

theorem leaf_affine (full : Full f R) (bp : 0 < b) (fits : b ≤ log X / 3)
    (mem : z ∈ leaves b (root X R)) : Affine X b R z :=
  (affine_root X b R).leaf (valid_root full bp fits) mem

end RootSieve.Signed.Node
