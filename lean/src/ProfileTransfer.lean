import Maximum
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

namespace RootSieve
open Polynomial Real Finset Filter

private theorem remove_exceptions {f : ℤ[X]} (hf : NoFixedPrime f) (N k : ℕ) :
    ∀ (m : ℕ) (P : Finset ℕ) (R : (p : ℕ) → Finset (ZMod p)) (b : ℤ), P.card ≤ k →
      (∀ p ∈ P, p.Prime ∧ (R p).card < p ∧ (N ≤ p → (R p).card ≤ (rootsAt f p).card)) →
      (∀ i : ℕ, i < m → ∃ p ∈ P, ((b + (i : ℤ) : ℤ) : ZMod p) ∈ R p) →
      m + 1 ≤ N.factorial * (H f k + 1) := by
  induction N with
  | zero =>
    intro m P R b size valid covered
    rw [Nat.factorial_zero, one_mul]
    exact Nat.succ_le_succ ((greatest hf k).2 ⟨P, R, b, size,
      fun p hp => ⟨(valid p hp).1, (valid p hp).2.2 (Nat.zero_le p)⟩, covered⟩)
  | succ p ih =>
    intro m P R b size valid covered
    rw [Nat.factorial_succ, mul_assoc]
    by_cases hp : p ∈ P
    swap
    · refine le_trans (ih m P R b size ?_ covered) (Nat.le_mul_of_pos_left _ (by omega))
      intro q hq
      obtain ⟨prime, small, bound⟩ := valid q hq
      have ne : q ≠ p := fun eq => hp (eq ▸ hq)
      exact ⟨prime, small, fun ge => bound (by omega)⟩
    obtain ⟨prime, small, _⟩ := valid p hp
    have gap : ((R p).image (fun x => (x - (b : ZMod p)).val)).card < (range p).card := by
      rw [card_range]
      exact card_image_le.trans_lt small
    obtain ⟨r, hr, miss⟩ := exists_mem_notMem_of_card_lt_card gap
    have rp := mem_range.mp hr
    let A := p.factorial * (H f k + 1)
    let S := fun q : ℕ => (R q).image (fun x => (x - ((b : ZMod q) + r)) * (p : ZMod q)⁻¹)
    by_contra! long
    have space : p * A ≤ m := (Nat.mul_le_mul_right A (Nat.le_succ p)).trans
      (Nat.le_of_lt_succ long)
    apply Nat.not_succ_le_self A
    refine ih A (P.erase p) S 0 (card_erase_le.trans size) ?_ ?_
    · intro q hq
      obtain ⟨ne, mem⟩ := mem_erase.mp hq
      obtain ⟨hqprime, hlt, bound⟩ := valid q mem
      exact ⟨hqprime, card_image_le.trans_lt hlt, fun ge =>
        card_image_le.trans (bound (by omega))⟩
    · intro j hj
      have pos : r + p*j < m := by
        calc
          _ < p * (j+1) := by rw [Nat.mul_succ]; omega
          _ ≤ p * A := Nat.mul_le_mul_left p hj
          _ ≤ m := space
      obtain ⟨q, hq, hit⟩ := covered _ pos
      have ne : q ≠ p := by
        rintro rfl
        apply miss
        refine mem_image.mpr ⟨_, hit, ?_⟩
        rw [Int.cast_add, Int.cast_natCast, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self,
          zero_mul, add_zero, add_sub_cancel_left, ZMod.val_natCast_of_lt rp]
      have cop := (Nat.coprime_primes prime (valid q hq).1).mpr ne.symm
      refine ⟨q, mem_erase.mpr ⟨ne, hq⟩, mem_image.mpr ⟨_, hit, ?_⟩⟩
      rw [zero_add, Int.cast_natCast, Int.cast_add, Int.cast_natCast, Nat.cast_add,
        Nat.cast_mul, ← add_assoc, add_sub_cancel_left, mul_comm (p : ZMod q),
        mul_assoc, ZMod.coe_mul_inv_eq_one p cop, mul_one]

private theorem scale_one {c : ℝ} (hc : 0 < c) :
    ∃ B : ℝ, 0 < B ∧ ∀ k : ℕ, 3 ≤ k →
      1 ≤ B * k ^ 2 * exp (-c * log (log k) ^ 2) := by
  let w (k : ℕ) := (k : ℝ) ^ 2 * exp (-c * log (log k) ^ 2)
  have late : ∀ᶠ k : ℕ in atTop, 1 ≤ w k := by
    have lg : Tendsto (fun k : ℕ => log k) atTop atTop :=
      tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    filter_upwards [lg.eventually ((isLittleO_pow_log_id_atTop (n := 2)).bound
      (by positivity : 0 < 1 / c)), lg.eventually_ge_atTop 1,
      eventually_gt_atTop (0 : ℕ)] with k bound high kp
    have pos : 0 < (k : ℝ) := Nat.cast_pos.mpr kp
    simp only [id_eq, Real.norm_of_nonneg (sq_nonneg _),
      Real.norm_of_nonneg (by linarith : 0 ≤ log k)] at bound
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hc] at bound
    have e : 1 ≤ exp (2 * log k + -c * log (log k) ^ 2) :=
      one_le_exp_iff.mpr (by linarith)
    unfold w
    rw [sq]
    rwa [exp_add, two_mul, exp_add, exp_log pos] at e
  obtain ⟨N, good⟩ := eventually_atTop.mp late
  obtain ⟨B, hB⟩ := ((Set.finite_Iio N).image (fun k => 1 / w k)).bddAbove
  refine ⟨max 1 B, zero_lt_one.trans_le (le_max_left ..), ?_⟩
  intro k hk
  have wp : 0 < w k := by
    have kp : 0 < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    unfold w
    positivity
  rw [mul_assoc]
  apply (div_le_iff₀ wp).mp
  by_cases h : k < N
  · exact (hB (Set.mem_image_of_mem _ h)).trans (le_max_right ..)
  · exact ((div_le_one wp).mpr (good k (le_of_not_gt h))).trans (le_max_left ..)

theorem eventual_cover {f : ℤ[X]} (hf : NoFixedPrime f) (saving : Saving f) (ν : ℕ → ℕ)
    (small : ∀ p : ℕ, p.Prime → ν p < p)
    (same : ∀ᶠ p : ℕ in atTop, p.Prime → ν p ≤ (rootsAt f p).card) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ k : ℕ, 3 ≤ k → ∀ m : ℕ, ∀ P : Finset ℕ,
      ∀ R : (p : ℕ) → Finset (ZMod p), ∀ b : ℤ, P.card ≤ k →
      (∀ p ∈ P, p.Prime ∧ (R p).card ≤ ν p) →
      (∀ i : ℕ, i < m → ∃ p ∈ P, ((b + (i : ℤ) : ℤ) : ZMod p) ∈ R p) →
      (m : ℝ) ≤ C * k ^ 2 * exp (-c * log (log k) ^ 2) := by
  obtain ⟨N, late⟩ := eventually_atTop.mp same
  obtain ⟨c, C, hc, hC, main⟩ := saving
  obtain ⟨B, bp, extra⟩ := scale_one hc
  have fp := Nat.factorial_pos N
  refine ⟨c, N.factorial * (C + B), hc, by positivity, ?_⟩
  intro k hk m P R b size valid covered
  have bound := remove_exceptions hf N k m P R b size (fun p hp =>
    ⟨(valid p hp).1, (valid p hp).2.trans_lt (small p (valid p hp).1),
      fun ge => (valid p hp).2.trans (late p ge (valid p hp).1)⟩) covered
  refine (Nat.cast_le.mpr ((Nat.le_succ m).trans bound)).trans ?_
  rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  exact (mul_le_mul_of_nonneg_left (add_le_add (main k hk) (extra k hk))
    (Nat.cast_nonneg _)).trans_eq (by ring)

end RootSieve
