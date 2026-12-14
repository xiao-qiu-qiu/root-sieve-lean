import SampleCenter
import JacobsthalHitRate

namespace RootSieve.Sample
open Real Finset Square Jacobsthal.Lists Jacobsthal.Spectrum
open Jacobsthal.Signed.Boundary (block mem_block)
open scoped Classical

variable {h n Q a r Y : ℕ} {draw : Draw h n} {terms : Choice h n → Term} {M : ℝ}
  {P : Finset ℕ}

theorem Valid.large_sieve (v : Valid Q a r draw terms M) (qp : 0 < Q)
    (sub : P ⊆ block Q) (short : length Y a r ≤ Q ^ 2) :
    (∑ q ∈ P, (q : ℝ) * ∑ c ∈ range q, center Y a r terms q c ^ 2) ≤
      (fareyFactor * (Q : ℝ) ^ 2) * ∑ t ∈ range (length Y a r), Draw.average (entry a r terms) t ^ 2 := by
  refine le_trans ?_ (affine_large_sieve (Draw.average (entry a r terms)) r qp short v.unit)
  exact sum_le_sum_of_subset_of_nonneg sub
    fun _ _ _ => mul_nonneg (Nat.cast_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _)

theorem Valid.density_bound (v : Valid Q a r draw terms M) (hn : 0 < n) (mp : 0 < M)
    (qp : 0 < Q) (sub : P ⊆ block Q) (ne : P.Nonempty) (short : length Y a r ≤ Q ^ 2)
    {overhead ratio : ℝ} (op : 0 ≤ overhead)
    (replace : ∀ q ∈ P, M / q ≤ 1 / (2 * M ^ 24))
    (long : (M ^ 20) ^ 200 ≤ (n : ℝ) ^ h) (copies : (n : ℝ) ^ h ≤ Q)
    (many : (Q : ℝ) ≤ ratio * P.card) (window : length Y a r * draw.rowCost ≤ overhead * Q)
    (moderate : 4 * fareyFactor * (overhead + 1) * ratio ≤ M ^ 1950) :
    density P (score Y terms) (1 / M ^ 24) ≤ 1 / (M ^ 20) ^ 100 := by
  refine sparse_lists_power (draw := draw) (entry := entry a r terms)
    (centered := center Y a r terms) (sieve := fareyFactor * (Q : ℝ) ^ 2)
    (cost := fareyFactor) (overhead := overhead) (ratio := ratio)
    (length := length Y a r) (lower := (Q : ℝ))
    hn v.consistent v.limited mp ne (Nat.cast_pos.mpr qp)
    (fun _ hq => Nat.cast_le.mpr (mem_block.mp (sub hq)).1.le) ?_
    (mul_nonneg fareyFactor_pos.le (sq_nonneg _)) (v.large_sieve qp sub short)
    fareyFactor_pos.le op le_rfl long copies many window moderate
  exact fun q hq _ hc => (v.replace hn Y (mem_block.mp (sub hq)).2.2 hc).trans (replace q hq)

theorem Valid.score_limit (v : Valid Q a r draw terms M) (hn : 0 < n) (Y : ℕ)
    {q : ℕ} (hp : q.Prime) (fresh : ∀ i, (terms i).coeff ≠ 0 → q ∉ (terms i).s) (c : ℕ) :
    |score Y terms q c| ≤ M := by
  have card : (Fintype.card (Choice h n) : ℝ) = (n : ℝ) ^ h := by simp [Choice]
  rw [score, ← div_eq_inv_mul, abs_div, abs_of_pos (by positivity : 0 < (n : ℝ) ^ h),
    div_le_iff₀ (by positivity), mul_comm M, ← card, ← card_univ, ← nsmul_eq_mul, ← sum_const]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  by_cases nz : (terms i).coeff = 0
  · rw [nz, zero_mul, abs_zero]
    exact (abs_nonneg _).trans (v.bound i)
  rw [abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (discrepancy_bound Y hp _
    (v.primes i nz) (fresh i nz) _)).trans (v.bound i)

theorem Valid.coverage {g : ℝ} (v : Valid Q a r draw terms (exp (g / 20))) (hn : 0 < n)
    (big : 100 ≤ g) (sub : P ⊆ block Q) (fresh : ∀ q ∈ P, ∀ i, (terms i).coeff ≠ 0 →
      q ∉ (terms i).s) (c : ℕ → ℕ) (small : ∀ q ∈ P, c q < q)
    (mean : P.card * exp (-1.1 * g) ≤ ∑ q ∈ P, score Y terms q (c q)) :
    P.card * exp (-2 * g) ≤
      ((P.filter fun q => c q ∈ kept (score Y terms) (exp (-1.2 * g)) q).card : ℝ) := by
  have limit (q : ℕ) (hq : q ∈ P) : score Y terms q (c q) ≤ exp (g / 20) :=
    (le_abs_self _).trans (v.score_limit hn Y (mem_block.mp (sub hq)).2.2 (fresh q hq) _)
  refine (Jacobsthal.Cartesian.hit_rate _ big limit mean).trans (Nat.cast_le.mpr (card_le_card ?_))
  intro q hq
  obtain ⟨mem, hi⟩ := mem_filter.mp hq
  exact mem_filter.mpr ⟨mem, mem_filter.mpr ⟨mem_range.mpr (small q mem), hi⟩⟩

end RootSieve.Sample
