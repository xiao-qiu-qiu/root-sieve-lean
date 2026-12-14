import ReturnFlow

open scoped Classical
namespace RootSieve.Signed.Node
open Real

def smallerFactors (z : ℕ) (v : ℝ) : Prop :=
  ∀ p : ℕ, p.Prime → p ∣ z → log p < v

theorem smallerFactors.mono {z : ℕ} {v w : ℝ} (small : smallerFactors z v) (le : v ≤ w) :
    smallerFactors z w := fun p hp h => (small p hp h).trans_le le

theorem smaller_one (v : ℝ) : smallerFactors 1 v :=
  fun _ hp dvd => (hp.not_dvd_one dvd).elim

variable {n n' z z' : Node} {b : ℝ} {l l' u u' p q : ℕ}

theorem leaf_suffix (mem : z ∈ leaves b n) (small : smallerFactors l z.v) :
    ∃ k : ℕ, z.d * l = n.d * k ∧ smallerFactors k n.v := by
  induction n using (measure rank).wf.induction with
  | h n ih =>
    rw [leaves] at mem
    split at mem
    · rw [List.mem_singleton] at mem
      subst z
      exact ⟨l, rfl, small⟩
    · obtain ⟨a, _, row⟩ := List.mem_flatMap.mp mem
      obtain ⟨x, _, hx⟩ := List.mem_flatMap.mp row
      obtain ⟨k, eq, hk⟩ := ih _ (rank_drop a.property x) hx
      obtain ⟨ha, _, lt⟩ := mem_band.mp a.property
      refine ⟨a.val * k, eq.trans (Nat.mul_assoc _ _ _), ?_⟩
      intro p hp dvd
      rcases hp.dvd_mul.mp dvd with h | h
      · rw [(Nat.prime_dvd_prime_iff_eq hp ha).mp h]
        exact lt
      · exact (hk p hp h).trans lt

theorem leaf_offset (mem : z ∈ leaves b n) (u : ℕ) :
    ∃ k : ℕ, z.r + z.d * u = n.r + n.d * k := by
  induction n using (measure rank).wf.induction with
  | h n ih =>
    rw [leaves] at mem
    split at mem
    · rw [List.mem_singleton] at mem
      subst z
      exact ⟨u, rfl⟩
    · obtain ⟨a, _, row⟩ := List.mem_flatMap.mp mem
      obtain ⟨x, _, hx⟩ := List.mem_flatMap.mp row
      obtain ⟨k, eq⟩ := ih _ (rank_drop a.property x) hx
      exact ⟨x.val + a.val * k, eq.trans (by simp only [next, add_assoc, mul_add, mul_assoc])⟩

private theorem same_prime {x : ZMod p} {y : ZMod q} (hd : 0 < n.d) (eqd : n.d = n'.d)
    (hp : p.Prime) (hq : q.Prime) (mem : z ∈ leaves b (n.next p x))
    (mem' : z' ∈ leaves b (n'.next q y)) (small : smallerFactors l z.v)
    (small' : smallerFactors l' z'.v) (prod : z.d * l = z'.d * l') : p = q := by
  obtain ⟨k, ek, sk⟩ := leaf_suffix mem small
  obtain ⟨k', ek', sk'⟩ := leaf_suffix mem' small'
  have same : n.d * p * k = n'.d * q * k' := ek.symm.trans (prod.trans ek')
  rw [← eqd, mul_assoc, mul_assoc] at same
  have eq := Nat.mul_left_cancel hd same
  by_contra ne
  have pd : p ∣ k' := by
    have dvd : p ∣ q * k' := eq ▸ dvd_mul_right _ _
    exact (hp.dvd_mul.mp dvd).resolve_left fun h => ne ((Nat.prime_dvd_prime_iff_eq hp hq).mp h)
  have qd : q ∣ k := by
    have dvd : q ∣ p * k := eq.symm ▸ dvd_mul_right _ _
    exact (hq.dvd_mul.mp dvd).resolve_left fun h => ne ((Nat.prime_dvd_prime_iff_eq hq hp).mp h).symm
  exact lt_asymm (sk q hq qd) (sk' p hp pd)

private theorem same_colour {x y : ZMod p} (hd : 0 < n.d) (hp : p.Prime)
    (mem : z ∈ leaves b (n.next p x)) (mem' : z' ∈ leaves b (n.next p y))
    (offset : z.r + z.d * u = z'.r + z'.d * u') : x = y := by
  let : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨k, ek⟩ := leaf_offset mem u
  obtain ⟨k', ek'⟩ := leaf_offset mem' u'
  have same := ek.symm.trans (offset.trans ek')
  simp only [next, add_assoc, mul_assoc, ← mul_add, Nat.add_left_cancel_iff] at same
  have eq := Nat.mul_left_cancel hd same
  simpa using congrArg (fun t : ℕ => (t : ZMod p)) eq

/-- The modulus alone determines the returning geometry, independently of the colours. -/
theorem decode_geometry (hd : 0 < n.d) (eqd : n.d = n'.d) (eqh : n.h = n'.h)
    (eqv : n.v = n'.v) (eqi : n.i = n'.i)
    (mem : z ∈ leaves b n) (mem' : z' ∈ leaves b n')
    (small : smallerFactors l z.v) (small' : smallerFactors l' z'.v)
    (prod : z.d * l = z'.d * l') :
    z.d = z'.d ∧ l = l' ∧ z.h = z'.h ∧ z.v = z'.v := by
  induction n using (measure rank).wf.induction generalizing n' with
  | h n ih =>
    have stop : n.stopped ↔ n'.stopped := by rw [stopped, stopped, eqd, eqh, eqv, eqi]
    rw [leaves] at mem mem'
    by_cases active : n.stopped
    · rw [ite_eq_left active, List.mem_singleton] at mem
      rw [ite_eq_left (stop.mp active), List.mem_singleton] at mem'
      subst z z'
      rw [← eqd] at prod
      exact ⟨eqd, Nat.mul_left_cancel hd prod, eqh, eqv⟩
    rw [ite_eq_right active] at mem
    rw [ite_eq_right (mt stop.mpr active)] at mem'
    obtain ⟨p, _, row⟩ := List.mem_flatMap.mp mem
    obtain ⟨q, _, row'⟩ := List.mem_flatMap.mp mem'
    obtain ⟨x, _, hx⟩ := List.mem_flatMap.mp row
    obtain ⟨y, _, hy⟩ := List.mem_flatMap.mp row'
    have hp := (mem_band.mp p.property).1
    have eq := same_prime hd eqd hp (mem_band.mp q.property).1 hx hy small small' prod
    exact ih _ (rank_drop p.property x) (Nat.mul_pos hd hp.pos)
      (by simp only [next, eqd, eq]) (by simp only [next, eqh, eq])
      (by simp only [next, eq]) (by simp only [next, eqi]) hx hy

/-- The offset selects the colour at each prime and recovers the remaining index. -/
theorem decode_leaf (hd : 0 < n.d) (mem : z ∈ leaves b n) (mem' : z' ∈ leaves b n)
    (small : smallerFactors l z.v) (small' : smallerFactors l' z'.v)
    (prod : z.d * l = z'.d * l') (offset : z.r + z.d * u = z'.r + z'.d * u') :
    z = z' ∧ l = l' ∧ u = u' := by
  induction n using (measure rank).wf.induction with
  | h n ih =>
    rw [leaves] at mem mem'
    by_cases stop : n.stopped
    · rw [ite_eq_left stop, List.mem_singleton] at mem mem'
      subst z z'
      exact ⟨rfl, Nat.mul_left_cancel hd prod, Nat.mul_left_cancel hd (Nat.add_left_cancel offset)⟩
    rw [ite_eq_right stop] at mem mem'
    obtain ⟨p, _, row⟩ := List.mem_flatMap.mp mem
    obtain ⟨q, _, row'⟩ := List.mem_flatMap.mp mem'
    obtain ⟨x, _, hx⟩ := List.mem_flatMap.mp row
    obtain ⟨y, _, hy⟩ := List.mem_flatMap.mp row'
    have hp := (mem_band.mp p.property).1
    have eq : p = q := Subtype.ext (same_prime hd rfl hp (mem_band.mp q.property).1 hx hy
      small small' prod)
    subst q
    have eq := same_colour hd hp hx hy offset
    subst y
    exact ih _ (rank_drop p.property x) (Nat.mul_pos hd hp.pos) hx hy

theorem leaves_pairwise (b : ℝ) {n : Node} (hd : 0 < n.d) :
    (leaves b n).Pairwise fun z z' => (z.d, z.r) ≠ (z'.d, z'.r) := by
  induction n using (measure rank).wf.induction with
  | h n ih =>
    rw [leaves]
    split
    · simp
    refine List.pairwise_flatMap.mpr ⟨?_, ?_⟩
    · intro p _
      have hp := (mem_band.mp p.property).1
      refine List.pairwise_flatMap.mpr ⟨fun x _ =>
        ih _ (rank_drop p.property x) (Nat.mul_pos hd hp.pos), ?_⟩
      apply (n.R p.val).nodup_toList.pairwise_of_forall_ne
      intro x _ y _ ne z hz z' hz' eq
      exact ne (same_colour (u := 0) (u' := 0) hd hp hz hz' (by simpa using congrArg Prod.snd eq))
    · apply (band b n.v).attach.nodup_toList.pairwise_of_forall_ne
      intro p _ q _ ne z hz z' hz' eq
      obtain ⟨x, _, hx⟩ := List.mem_flatMap.mp hz
      obtain ⟨y, _, hy⟩ := List.mem_flatMap.mp hz'
      exact ne (Subtype.ext (same_prime hd rfl (mem_band.mp p.property).1 (mem_band.mp q.property).1
        hx hy (smaller_one _) (smaller_one _) (by simpa using congrArg Prod.fst eq)))

theorem leaves_nodup (b : ℝ) {n : Node} (hd : 0 < n.d) :
    ((leaves b n).map fun z => (z.d, z.r)).Nodup :=
  List.nodup_iff_pairwise_ne.mpr (List.pairwise_map.mpr (leaves_pairwise b hd))

end RootSieve.Signed.Node
