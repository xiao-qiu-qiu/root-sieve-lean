import Convolution

namespace RootSieve
open Finset Real

/-- Bounded errors in the logarithmic main term give uniformly bounded weight
on each dyadic interval, hence a linear first moment. -/
theorem first_moment {w : ℕ → ℝ} (hw : ∀ p, 0 ≤ w p) {a D : ℝ} (ha : 0 < a)
    (h : ∀ t : ℝ, 1 ≤ t → |sqSum w (exp t) - a * t| ≤ D) :
    ∃ B : ℝ, 0 < B ∧ ∀ Q : ℕ, 1 ≤ Q →
      ∑ d ∈ (Icc 1 Q).filter Squarefree, (∏ p ∈ d.primeFactors, w p) * (d : ℝ) ≤ B * Q := by
  let S (Q : ℕ) := (Icc 1 Q).filter Squarefree
  let W (d : ℕ) := ∏ p ∈ d.primeFactors, w p
  let N := ⌈exp 1⌉₊
  have hW (d : ℕ) : 0 ≤ W d := prod_nonneg fun p _ => hw p
  have hmono : Monotone S := fun _ _ hle =>
    filter_subset_filter Squarefree (Icc_subset_Icc_right hle)
  have hN : exp 1 ≤ (N : ℝ) := Nat.le_ceil _
  have hNpos : 0 < N := by exact_mod_cast (exp_pos 1).trans_le hN
  have approx (q : ℕ) (hq : N ≤ q) : |(∑ d ∈ S q, W d) - a * log q| ≤ D := by
    have hq0 : 0 < (q : ℝ) := by exact_mod_cast hNpos.trans_le hq
    have hq1 := (le_log_iff_exp_le hq0).mpr (hN.trans (Nat.cast_le.mpr hq))
    simpa only [exp_log hq0, sqSum, Nat.floor_natCast, S, W] using h _ hq1
  let K := a * log 3 + 2 * D
  have hD : 0 ≤ D := (abs_nonneg _).trans (h 1 le_rfl)
  have hK : 0 < K := add_pos_of_pos_of_nonneg (mul_pos ha (log_pos (by norm_num)))
    (by positivity)
  let B := max (∑ d ∈ S (2 * N), W d) (2 * K)
  have hB : 2 * K ≤ B := le_max_right _ _
  have hBpos : 0 < B := lt_of_lt_of_le (by positivity) hB
  refine ⟨B, hBpos, ?_⟩
  intro Q
  change 1 ≤ Q → ∑ d ∈ S Q, W d * (d : ℝ) ≤ B * Q
  induction Q using Nat.strong_induction_on with
  | ind Q ih =>
    intro hQ
    have bound (d : ℕ) (hd : d ∈ S Q) : W d * (d : ℝ) ≤ W d * Q :=
      mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (mem_Icc.mp (mem_filter.mp hd).1).2) (hW d)
    by_cases small : Q ≤ 2 * N
    · refine (sum_le_sum bound).trans ?_
      rw [← sum_mul]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact (sum_le_sum_of_subset_of_nonneg (hmono small) (fun d _ _ => hW d)).trans
        (le_max_left _ _)
    let q := Q / 2
    have hq : N ≤ q := by dsimp [q]; omega
    have hq0 := hNpos.trans_le hq
    have hlt : q < Q := Nat.div_lt_self hQ (by decide)
    have hratio : (Q : ℝ) ≤ 3 * q := by exact_mod_cast (show Q ≤ 3 * q by dsimp [q]; omega)
    have hlog : log Q ≤ log 3 + log q := by
      rw [← log_mul (by norm_num) (by positivity)]
      exact log_le_log (by positivity) hratio
    have upper : ∑ d ∈ S Q \ S q, W d ≤ K := by
      rw [sum_sdiff_eq_sub (hmono hlt.le)]
      unfold K
      linarith only [(abs_le.mp (approx Q (hq.trans hlt.le))).2,
        (abs_le.mp (approx q hq)).1, mul_le_mul_of_nonneg_left hlog ha.le]
    have half : 2 * (q : ℝ) ≤ Q := by exact_mod_cast (show 2 * q ≤ Q by dsimp [q]; omega)
    rw [← sum_sdiff (hmono hlt.le)]
    calc
      _ ≤ K * Q + B * q := by
        refine add_le_add ?_ (ih q hlt hq0)
        refine (sum_le_sum (fun d hd => bound d (mem_sdiff.mp hd).1)).trans ?_
        rw [← sum_mul]
        exact mul_le_mul_of_nonneg_right upper (by positivity)
      _ ≤ _ := by
        linarith only [mul_le_mul_of_nonneg_left half hBpos.le,
          mul_le_mul_of_nonneg_right hB (Nat.cast_nonneg (α := ℝ) Q)]

end RootSieve
