import PanelChoice

namespace RootSieve.Signed.Panel
open Real Finset
open Jacobsthal.Signed.Boundary (block mem_block)

private theorem dyadic {p k : ℕ} (hp : p.Prime) :
    p ∈ block (2 ^ k) ↔ Nat.log 2 (p - 1) = k := by
  have := hp.two_le
  rw [mem_block, Nat.log_eq_iff (b := 2) (n := p - 1) (m := k)
    (Or.inr ⟨by norm_num, by omega⟩), pow_succ']
  exact ⟨fun _ => by omega, fun _ => ⟨by omega, by omega, hp⟩⟩

private theorem logs {p Q : ℕ} {A : Table} (pos : 0 < Q) (hp : p ∈ labelled A Q) :
    log Q ≤ log p ∧ log p ≤ log (2 * (Q : ℝ)) := by
  obtain ⟨lo, hi, prime⟩ := mem_block.mp (mem_filter.mp hp).1
  exact ⟨log_le_log (Nat.cast_pos.mpr pos) (Nat.cast_le.mpr lo.le),
    log_le_log (Nat.cast_pos.mpr prime.pos) (by exact_mod_cast hi)⟩

theorem pick {Y : ℕ} (large : 1000 ≤ log Y) (A : Table) (g : ℕ → ℝ)
    (nn : ∀ q, 0 ≤ g q) {m cap : ℝ} (mp : 0 < m)
    (low : m ≤ ∑ q ∈ (band (0.361 * log Y) (0.364 * log Y)).filter
      (fun q => 1 ≤ (A q).card), 1 / (q : ℝ))
    (bound : (∑ q ∈ second Y, 1 / (q : ℝ) * g q) ≤ cap) :
    ∃ Q : ℕ, 0.36 * log Y ≤ log Q ∧ log (2 * (Q : ℝ)) < 0.365 * log Y ∧
      (∑ q ∈ labelled A Q, g q) ≤ (labelled A Q).card * (2 * (cap / m)) := by
  let inner := (band (0.361 * log Y) (0.364 * log Y)).filter (fun q => 1 ≤ (A q).card)
  let I := inner.image (fun q => Nat.log 2 (q - 1))
  let parts := fun k : ℕ => labelled A (2 ^ k)
  have cover : inner ⊆ I.biUnion parts := by
    intro q hq
    obtain ⟨mem, label⟩ := mem_filter.mp hq
    exact mem_biUnion.mpr ⟨_, mem_image_of_mem _ hq,
      mem_filter.mpr ⟨(dyadic (mem_band.mp mem).1).mpr rfl, label⟩⟩
  have disj : Set.PairwiseDisjoint (↑I : Set ℕ) parts := by
    refine Finset.pairwiseDisjoint_iff.mpr ?_
    rintro k _ j _ ⟨q, hq⟩
    obtain ⟨a, b⟩ := mem_inter.mp hq
    have prime := (mem_block.mp (mem_filter.mp a).1).2.2
    exact ((dyadic prime).mp (mem_filter.mp a).1).symm.trans ((dyadic prime).mp (mem_filter.mp b).1)
  have fit (k : ℕ) (hk : k ∈ I) :
      0.36 * log Y ≤ log ((2 ^ k : ℕ) : ℝ) ∧
      log (2 * ((2 ^ k : ℕ) : ℝ)) < 0.365 * log Y := by
    obtain ⟨q, hq, eq⟩ := mem_image.mp hk
    obtain ⟨mem, label⟩ := mem_filter.mp hq
    obtain ⟨prime, lo, hi⟩ := mem_band.mp mem
    have inside : q ∈ labelled A (2 ^ k) := mem_filter.mpr ⟨(dyadic prime).mpr eq, label⟩
    obtain ⟨l, r⟩ := logs (by positivity) inside
    have step : log (2 * ((2 ^ k : ℕ) : ℝ)) = log 2 + log ((2 ^ k : ℕ) : ℝ) :=
      log_mul (by norm_num) (by positivity)
    constructor <;> linarith only [step, l, r, large, lo, hi, log_two_lt_d9]
  have sub : I.biUnion parts ⊆ second Y := by
    intro q hq
    obtain ⟨k, hk, mem⟩ := mem_biUnion.mp hq
    obtain ⟨lo, hi⟩ := fit k hk
    obtain ⟨l, r⟩ := logs (by positivity) mem
    exact mem_band.mpr ⟨(mem_block.mp (mem_filter.mp mem).1).2.2, lo.trans l, r.trans_lt hi⟩
  have enough := low.trans (sum_le_sum_of_subset_of_nonneg cover (fun _ _ _ => by positivity))
  have spent := (sum_le_sum_of_subset_of_nonneg sub
    (fun q _ _ => mul_nonneg (by positivity) (nn q))).trans bound
  rw [sum_biUnion disj] at enough spent
  have ne : I.Nonempty := by
    by_contra empty
    rw [not_nonempty_iff_eq_empty.mp empty, sum_empty] at enough
    exact mp.not_ge enough
  have price : 0 ≤ cap / m := div_nonneg
    ((sum_nonneg fun q _ => mul_nonneg (by positivity) (nn q)).trans bound) mp.le
  have total : (∑ k ∈ I, ∑ q ∈ parts k, 1 / (q : ℝ) * g q) ≤
      ∑ k ∈ I, (∑ q ∈ parts k, 1 / (q : ℝ)) * (cap / m) := by
    rw [← sum_mul]
    refine spent.trans (le_trans ?_ (mul_le_mul_of_nonneg_right enough price))
    rw [mul_comm, div_mul_cancel₀ _ mp.ne']
  obtain ⟨k, hk, cheap⟩ := exists_le_of_sum_le ne total
  refine ⟨2 ^ k, (fit k hk).1, (fit k hk).2, ?_⟩
  have pos : 0 < ((2 ^ k : ℕ) : ℝ) := by positivity
  let Q := ((2 ^ k : ℕ) : ℝ)
  have mass : (∑ q ∈ parts k, 1 / (q : ℝ)) ≤ (parts k).card * (1 / Q) := by
    rw [← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun _ hq => one_div_le_one_div_of_le pos
      (Nat.cast_le.mpr (mem_block.mp (mem_filter.mp hq).1).1.le)
  calc
    _ ≤ (2 * Q) * ∑ q ∈ parts k, 1 / (q : ℝ) * g q := by
      rw [mul_sum]
      apply sum_le_sum
      intro q hq
      obtain ⟨_, le, prime⟩ := mem_block.mp (mem_filter.mp hq).1
      have qp : 0 < (q : ℝ) := by exact_mod_cast prime.pos
      rw [← mul_assoc, mul_one_div]
      exact le_mul_of_one_le_left (nn q) ((one_le_div qp).mpr (by unfold Q; exact_mod_cast le))
    _ ≤ (2 * Q) * ((parts k).card * (1 / Q) * (cap / m)) :=
      mul_le_mul_of_nonneg_left (cheap.trans (mul_le_mul_of_nonneg_right mass price))
        (by unfold Q; positivity)
    _ = _ := by
      change 2 * Q * ((parts k).card * (1 / Q) * (cap / m)) = (parts k).card * (2 * (cap / m))
      have : 0 < Q := pos
      field_simp

end RootSieve.Signed.Panel
