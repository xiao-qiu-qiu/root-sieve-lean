import SharpUpper
import SignedTransfer
import Mathlib.Analysis.SpecialFunctions.Log.Monotone

namespace RootSieve
open Finset Real Filter Polynomial

private theorem frame_cost_le {x h : ℝ} (hx : exp 2 ≤ x) (hle : x ≤ exp h) :
    Signed.cost h ≤ log x ^ 2 / x := by
  have hx0 := (exp_pos 2).trans_le hx
  have h0 : 0 ≤ h := by linarith [exp_le_exp.mp (hx.trans hle)]
  have hmono : log (exp h) / √(exp h) ≤ log x / √x :=
    log_div_sqrt_antitoneOn hx (hx.trans hle) hle
  rw [log_exp] at hmono
  have hs := pow_le_pow_left₀ (by positivity) hmono 2
  rwa [div_pow, div_pow, sq_sqrt (exp_pos _).le, sq_sqrt hx0.le] at hs

private theorem frame_count_le (R : Table) {m n : ℕ} {h t : ℝ}
    (hm : m ≤ n + 1) (hn : (n : ℝ) ≤ exp h) (ht : h ≤ 2 * t) :
    Signed.count R m t ≤ (survivors R 0 n).card + 1 := by
  classical
  have sub : sift R m ⌈exp t⌉₊ ⊆ insert n (survivors R 0 n) := by
    intro i hi
    obtain ⟨hir, free⟩ := mem_filter.mp hi
    have him := mem_range.mp hir
    by_cases he : i = n
    · exact mem_insert.mpr (Or.inl he)
    refine mem_insert.mpr (Or.inr (mem_filter.mpr ⟨mem_range.mpr (by omega), ?_⟩))
    intro p hp hpn
    apply free p hp
    rw [Nat.lt_ceil]
    have hs : (p : ℝ) ^ 2 < (exp t) ^ 2 := by
      rw [sq (exp t), ← exp_add, ← two_mul]
      exact lt_of_lt_of_le (by exact_mod_cast hpn : (p : ℝ) ^ 2 < n)
        (hn.trans (exp_le_exp.mpr ht))
    exact lt_of_pow_lt_pow_left₀ 2 (exp_pos t).le hs
  exact (card_le_card sub).trans (card_insert_le ..)

/-- The sharp upper bound on a real frame, uniformly for 1 ≤ h / t ≤ 2. -/
theorem sharp_frame {f : ℤ[X]} (hf : NoFixedPrime f) {a D : ℝ} (ha : 0 < a)
    (asym : ∀ t : ℝ, 1 ≤ t → |sqSum (ratio f) (exp t) - a * t| ≤ D) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ h : ℝ in atTop, ∀ (m : ℕ) (R : Table) (t : ℝ),
      |(m : ℝ) - exp h| ≤ 1 → 1 ≤ h / t → h / t ≤ 2 → 0 < t → Full f R →
      a * Signed.cost h * (Signed.count R m t : ℝ) ≤ 2 * h + K := by
  obtain ⟨C, hC, upper⟩ := sharp_upper hf ha asym
  obtain ⟨N, hN⟩ := eventually_atTop.mp upper
  refine ⟨C + a * (log (exp 2) ^ 2 / exp 2), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (N : ℝ), eventually_ge_atTop (exp 2)]
    with h hlarge h2 m R t hm _hlow hhigh ht full
  let n := ⌊exp h⌋₊
  have hn : (n : ℝ) ≤ exp h := Nat.floor_le (exp_pos _).le
  have hn' : h ≤ n := by
    dsimp [n]
    linarith [add_one_le_exp h, Nat.lt_floor_add_one (exp h)]
  have hn2 := h2.trans hn'
  have hm' : m ≤ n + 1 := by
    have lt : (m : ℝ) < n + 2 := by
      dsimp [n]
      linarith [(abs_le.mp hm).2, Nat.lt_floor_add_one (exp h)]
    have : m < n + 2 := by exact_mod_cast lt
    omega
  have hcount := frame_count_le R hm' hn ((div_le_iff₀ ht).mp hhigh)
  have hcost : 0 ≤ Signed.cost h := by unfold Signed.cost; positivity
  have hlog := log_le_log ((exp_pos _).trans_le hn2) hn
  rw [log_exp] at hlog
  have hupper := hN n (Nat.cast_le.mp (hlarge.trans hn')) R 0 full
  calc
    _ ≤ a * Signed.cost h * ((survivors R 0 n).card + 1 : ℝ) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hcount) (mul_nonneg ha.le hcost)
    _ ≤ 2 * h + C + a * (log (exp 2) ^ 2 / exp 2) := by
      rw [mul_add, mul_one]
      refine add_le_add ?_ (mul_le_mul_of_nonneg_left
        (frame_cost_le le_rfl (hn2.trans hn)) ha.le)
      calc
        _ ≤ a * (log n ^ 2 / n) * (survivors R 0 n).card :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (frame_cost_le hn2 hn) ha.le)
            (Nat.cast_nonneg _)
        _ = a * log n ^ 2 * (survivors R 0 n).card / n := by ring
        _ ≤ _ := hupper.trans (by linarith only [hlog])
    _ = _ := by ring

end RootSieve
