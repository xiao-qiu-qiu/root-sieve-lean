import ReturnFlow

open scoped Classical
namespace RootSieve.Signed.Node
open Real Finset

noncomputable def two (R : Table) (X p q : ℕ) (x : ZMod p) (y : ZMod q) :=
  ((root X R).next p x).next q y

variable {R : Table} {X p q p' q' : ℕ} {b : ℝ}
  {x : ZMod p} {y : ZMod q} {x' : ZMod p'} {y' : ZMod q'}

private theorem two_stop (hp : p.Prime) (hq : q.Prime)
    (close : (log X - log p) / 4 ≤ log q) : (two R X p q x y).stopped := by
  have big := hq.one_lt.trans_le (Nat.le_mul_of_pos_left q hp.pos)
  simp only [stopped, two, next, root, one_mul, Bool.not_true, Bool.not_false]
  exact ⟨big.ne', True.intro, by linarith only [close]⟩

theorem two_mem (hp : p ∈ band b (log X / 3)) (hq : q ∈ band b (log p))
    (close : (log X - log p) / 4 ≤ log q) (hx : x ∈ R p) (hy : y ∈ child R p x q) :
    two R X p q x y ∈ leaves b (root X R) := by
  have first : ¬(root X R).stopped := by simp [root, stopped]
  have second : ¬((root X R).next p x).stopped := by simp [root, next, stopped]
  rw [leaves, ite_eq_right first]
  refine List.mem_flatMap.mpr ⟨⟨p, hp⟩, by simp, List.mem_flatMap.mpr ⟨x, ?_, ?_⟩⟩
  · exact mem_toList.mpr hx
  rw [leaves, ite_eq_right second]
  refine List.mem_flatMap.mpr ⟨⟨q, hq⟩, by simp, List.mem_flatMap.mpr ⟨y, ?_, ?_⟩⟩
  · exact mem_toList.mpr hy
  change two R X p q x y ∈ leaves b (two R X p q x y)
  rw [leaves, ite_eq_left (two_stop (mem_band.mp hp).1 (mem_band.mp hq).1 close)]
  exact List.mem_singleton_self _

/-- The last cutoff gives `q`, the divisor gives `p`, and the offset gives both colours. -/
theorem two_inj (hp : p.Prime) (hq : q.Prime) (hq' : q'.Prime)
    (eq : two R X p q x y = two R X p' q' x' y') :
    p = p' ∧ q = q' ∧ HEq x x' ∧ HEq y y' := by
  have same : log q = log q' := congrArg Node.v eq
  have qq := congrArg Real.exp same
  rw [exp_log (by exact_mod_cast hq.pos), exp_log (by exact_mod_cast hq'.pos),
    Nat.cast_inj] at qq
  subst q'
  have dd : 1 * p * q = 1 * p' * q := congrArg Node.d eq
  rw [one_mul, one_mul] at dd
  have pp := Nat.mul_right_cancel hq.pos dd
  subst p'
  let : NeZero p := ⟨hp.ne_zero⟩
  let : NeZero q := ⟨hq.ne_zero⟩
  have rr := congrArg Node.r eq
  simp only [two, next, root, zero_add, one_mul] at rr
  have xx : x = x' := by simpa using congrArg (fun n : ℕ => (n : ZMod p)) rr
  subst x'
  have yy := Nat.mul_left_cancel hp.pos (Nat.add_left_cancel rr)
  have : y = y' := by simpa using congrArg (fun n : ℕ => (n : ZMod q)) yy
  subst y'
  exact ⟨rfl, rfl, HEq.rfl, HEq.rfl⟩

private theorem two_mass (bp : 0 < b) (hp : p ∈ band b (log X / 3))
    (hq : q ∈ band b (log p)) :
    1 / (p : ℝ) * (1 / (q : ℝ)) ≤ mass X (two R X p q x y) := by
  obtain ⟨prime, lo, hi⟩ := mem_band.mp hp
  obtain ⟨prime', lo', hi'⟩ := mem_band.mp hq
  have xp : 0 < log X := by linarith
  have pos : 0 < log X - log p - log q := by linarith
  have divpos := div_pos pos xp
  have le : (log X - log p - log q) / log X ≤ 1 := (div_le_one xp).mpr (by linarith)
  have pp : 0 < (p : ℝ) := by exact_mod_cast prime.pos
  have qp : 0 < (q : ℝ) := by exact_mod_cast prime'.pos
  simp only [mass, two, next, root, one_mul, Nat.cast_mul, div_mul_div_comm]
  exact one_div_le_one_div_of_le (by positivity)
    (mul_le_of_le_one_right (by positivity) (pow_le_one₀ divpos.le le))

private theorem branch_nonneg {pay : Node → ℝ} (hpay : ∀ z, 0 ≤ pay z) (n : Node) :
    0 ≤ total X b n pay := by
  apply List.sum_nonneg
  intro z hz
  obtain ⟨w, _, rfl⟩ := List.mem_map.mp hz
  exact mul_nonneg (mass_nonneg _ _) (hpay _)

/-- The second set of primes may depend on the first prime. -/
theorem two_extract (R : Table) (X : ℕ) (bp : 0 < b) (P : Finset ℕ) (S : ℕ → Finset ℕ)
    (first : P ⊆ band b (log X / 3)) (second : ∀ p ∈ P, S p ⊆ band b (log p))
    (close : ∀ p ∈ P, ∀ q ∈ S p, (log X - log p) / 4 ≤ log q)
    (pay : Node → ℝ) (hpay : ∀ z, 0 ≤ pay z) :
    (∑ p ∈ P, ∑ x ∈ R p, ∑ q ∈ S p, ∑ y ∈ child R p x q,
      (1 / (p : ℝ) * (1 / (q : ℝ))) * pay (two R X p q x y)) ≤ total X b (root X R) pay := by
  rw [total_step _ _ _ (by simp [stopped, root] : ¬(root X R).stopped)]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg first
    (fun _ _ _ => sum_nonneg fun _ _ => branch_nonneg hpay _))
  refine sum_le_sum fun p hp => sum_le_sum fun x _ => ?_
  rw [total_step _ _ _ (by simp [stopped, root, next] : ¬((root X R).next p x).stopped)]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (second p hp)
    (fun _ _ _ => sum_nonneg fun _ _ => branch_nonneg hpay _))
  refine sum_le_sum fun q hq => sum_le_sum fun y _ => ?_
  have a := first hp
  have c := second p hp hq
  have stop : (two R X p q x y).stopped :=
    two_stop (mem_band.mp a).1 (mem_band.mp c).1 (close p hp q hq)
  change _ ≤ total X b (two R X p q x y) pay
  rw [total, leaves, ite_eq_left stop, List.map_singleton, List.sum_singleton]
  exact mul_le_mul_of_nonneg_right (two_mass bp a c) (hpay _)

private theorem fixed_bands (bp : 0 < b) (fits : b ≤ 0.25 * log X)
    (hp : p ∈ band (0.27 * log X) (0.28 * log X))
    (hq : q ∈ band (0.25 * log X) (0.26 * log X)) :
    p ∈ band b (log X / 3) ∧ q ∈ band b (log p) ∧ (log X - log p) / 4 ≤ log q := by
  obtain ⟨prime, lo, hi⟩ := mem_band.mp hp
  obtain ⟨prime', lo', hi'⟩ := mem_band.mp hq
  exact ⟨mem_band.mpr ⟨prime, by linarith, by linarith⟩,
    mem_band.mpr ⟨prime', fits.trans lo', by linarith⟩, by linarith⟩

theorem two_mem_fixed (bp : 0 < b) (fits : b ≤ 0.25 * log X)
    (hp : p ∈ band (0.27 * log X) (0.28 * log X))
    (hq : q ∈ band (0.25 * log X) (0.26 * log X))
    (hx : x ∈ R p) (hy : y ∈ child R p x q) : two R X p q x y ∈ leaves b (root X R) := by
  obtain ⟨a, c, close⟩ := fixed_bands bp fits hp hq
  exact two_mem a c close hx hy

theorem two_extract_fixed (R : Table) (X : ℕ) (bp : 0 < b) (fits : b ≤ 0.25 * log X)
    (pay : Node → ℝ) (hpay : ∀ z, 0 ≤ pay z) :
    (∑ p ∈ band (0.27 * log X) (0.28 * log X), ∑ x ∈ R p,
      ∑ q ∈ band (0.25 * log X) (0.26 * log X), ∑ y ∈ child R p x q,
        (1 / (p : ℝ) * (1 / (q : ℝ))) * pay (two R X p q x y)) ≤ total X b (root X R) pay := by
  refine two_extract R X bp _ (fun _ => band (0.25 * log X) (0.26 * log X)) ?_ ?_ ?_ pay hpay
  · intro p hp
    obtain ⟨prime, lo, hi⟩ := mem_band.mp hp
    exact mem_band.mpr ⟨prime, by linarith, by linarith⟩
  · exact fun _ hp _ hq => (fixed_bands bp fits hp hq).2.1
  · exact fun _ hp _ hq => (fixed_bands bp fits hp hq).2.2

end RootSieve.Signed.Node
