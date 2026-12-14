import TotalCost
import WindowMass
import Scales
import Absorption

namespace RootSieve
open Filter Polynomial Real

def SqrtLower (f : ℤ[X]) (A : ℝ) : Prop :=
  ∀ᶠ m : ℕ in atTop, ∀ (R : Table) (a : ℤ), Full f R →
    A * m * log (log m) ^ 2 / log m ^ 2 ≤ (survivors R a m).card

/-- Section 7 without exceptional primes. Both endpoint estimates are uniform in the table. -/
theorem saving_of_sqrt {f : ℤ[X]} (hf : NoFixedPrime f) {A C : ℝ}
    (ha : 0 < A) (hc : 0 < C) (upper : SqrtUpper f C) (lower : SqrtLower f A) : Saving f := by
  obtain ⟨D, hd, mass⟩ := window_mass
  let B : ℝ := 8 * f.natDegree * C * D + 3 * f.natDegree + 1
  have hb : 0 < B := by unfold B; positivity
  obtain ⟨c, pos, small⟩ := absorb (A / 9) B (by positivity) hb
  obtain ⟨N, hn⟩ := eventually_atTop.1 lower
  obtain ⟨K, good⟩ := eventually_atTop.1 ((scales pos).and (small.and
    (eventually_ge_atTop (max N 2))))
  apply saving_of_endpoint hf pos K
  intro k hk m P R a budget primes full
  let L := log k
  let t := log L
  let Z := ⌊(k : ℝ) * L ^ 3⌋₊
  obtain ⟨s, sB, kn⟩ := good k hk
  obtain ⟨hl, ht, hz, low, zlog, mlog, high, lo, gap, hi⟩ := s
  have lp : 0 < L := by exact lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2) hl
  have km : k ≤ m := by
    have lk : 1 ≤ L ^ 3 := one_le_pow₀ (le_trans (by norm_num : (1 : ℝ) ≤ 2) hl)
    exact Nat.cast_le (α := ℝ) |>.mp ((le_mul_of_one_le_right (Nat.cast_nonneg k) lk).trans hi)
  have hm := (le_max_right N 2).trans (kn.trans km)
  have mp : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hmass := fun Q => mass Q m Z L t c hl ht pos hz hm lo mlog zlog
  have cost := combined_cost a hf full hc upper budget primes hm hl gap hz low hi hmass
  have lower' := (endpoint_lower ha mp hl (rfl : t = log L) lo high).trans
    (hn m ((le_max_left N 2).trans (kn.trans km)) R a full)
  have b1 : 8 * f.natDegree * C * D ≤ B := by unfold B; linarith [Nat.cast_nonneg (α := ℝ) f.natDegree]
  have b2 : 3 * (f.natDegree : ℝ) ≤ B := by
    unfold B
    linarith [show 0 ≤ 8 * (f.natDegree : ℝ) * C * D by positivity]
  have tp : 0 < t := zero_lt_one.trans_le ht
  apply (Nat.cast_lt (α := ℝ)).mp
  refine cost.trans_lt (lt_of_lt_of_le (mul_lt_mul_of_pos_right ?_ (by positivity)) lower')
  rw [← mul_assoc]
  exact lt_of_le_of_lt (add_le_add (mul_le_mul_of_nonneg_right b1 (by positivity))
    (div_le_div_of_nonneg_right b2 lp.le)) sB

end RootSieve
