import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace RootSieve
open Finset Filter Real
open scoped Topology

private theorem unit_reciprocal {A B : Finset ℕ} {δ L x y : ℝ}
    (hδ : 0 < δ) (hL : 0 < L) (hy : 0 < y) (hxy : 2 * x ≤ y) (hlog : log y ≤ L)
    (hAB : A ⊆ B) (hp : ∀ p ∈ B, 0 < (p : ℝ) ∧ (p : ℝ) ≤ y)
    (ha : ∑ p ∈ A, log (p : ℝ) ≤ 5 * δ / 4 * x)
    (hb : 3 * δ / 4 * y ≤ ∑ p ∈ B, log (p : ℝ)) :
    δ / 8 ≤ L * ((∑ p ∈ B, (p : ℝ)⁻¹) - ∑ p ∈ A, (p : ℝ)⁻¹) := by
  apply le_of_mul_le_mul_left _ hy
  rw [← sum_sdiff_eq_sub hAB, ← mul_assoc, mul_sum]
  calc
    _ ≤ ∑ p ∈ B \ A, log (p : ℝ) := by
      rw [sum_sdiff_eq_sub hAB]
      linarith only [ha, hb, mul_le_mul_of_nonneg_left hxy hδ.le]
    _ ≤ _ := by
      apply sum_le_sum
      intro p h
      obtain ⟨hpos, hpy⟩ := hp p (mem_sdiff.mp h).1
      refine ((log_le_log hpos hpy).trans hlog).trans ?_
      rw [← div_eq_mul_inv, le_div_iff₀ hpos, mul_comm L]
      exact mul_le_mul_of_nonneg_right hpy hL.le

/-- Positive logarithmically weighted density gives a uniform lower bound on the
reciprocal sum in the prime window used in (S). -/
theorem reciprocal_of_density (good : ℕ → Prop) [DecidablePred good] {δ : ℝ} (hδ : 0 < δ)
    (hd : Tendsto (fun x : ℝ => (∑ p ∈ Nat.primesLE ⌊x⌋₊ with good p, log p) / x)
      atTop (𝓝 δ)) :
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ L : ℝ in atTop,
      b ≤ ∑ p ∈ Nat.primesLE ⌊exp (0.09 * L)⌋₊ with good p ∧ exp (L ^ (0.05 : ℝ)) ≤ p,
        (p : ℝ)⁻¹ := by
  obtain ⟨X, hX⟩ := eventually_atTop.mp
    ((hd.eventually_const_lt (show 3 * δ / 4 < δ by linarith)).and
      (hd.eventually_lt_const (show δ < 5 * δ / 4 by linarith)))
  refine ⟨δ / 400, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (400 : ℝ), eventually_ge_atTop (20 * X)] with L hL hX0
  have hpos : 0 < L := by linarith
  let n := ⌊L / 25⌋₊
  let y (i : ℕ) := exp (L / 20 + i)
  let P (i : ℕ) := (Nat.primesLE ⌊y i⌋₊).filter good
  let R (i : ℕ) := ∑ p ∈ P i, (p : ℝ)⁻¹
  have hy (i : ℕ) : 0 < y i := exp_pos _
  have hlarge (i : ℕ) : X ≤ y i := by
    dsimp [y]
    linarith [add_one_le_exp (L / 20 + i), Nat.cast_nonneg (α := ℝ) i]
  have hmono : Monotone P := by
    intro i j hij
    exact filter_subset_filter good (Nat.primesLE_mono (Nat.floor_mono
      (exp_le_exp.mpr (add_le_add_right (Nat.cast_le.mpr hij) _))))
  have htop : L / 20 + (n : ℝ) ≤ 0.09 * L := by
    dsimp [n]
    linarith [Nat.floor_le (show 0 ≤ L / 25 by positivity)]
  have hstep : ∀ i ∈ range n, δ / 8 ≤ L * (R (i + 1) - R i) := by
    intro i hi
    have hnext : 2 * y i ≤ y (i + 1) := by
      dsimp [y]
      rw [Nat.cast_add, Nat.cast_one, ← add_assoc, exp_add (L / 20 + i), mul_comm 2]
      exact mul_le_mul_of_nonneg_left (by linarith [add_one_le_exp 1]) (exp_pos _).le
    have hlog : log (y (i + 1)) ≤ L := by
      dsimp [y]
      rw [log_exp]
      have hcast : ((i + 1 : ℕ) : ℝ) ≤ n := Nat.cast_le.mpr (mem_range.mp hi)
      linarith
    apply unit_reciprocal hδ hpos (hy _) hnext hlog (hmono (Nat.le_succ i))
    · intro p hp
      have hmem := (mem_filter.mp hp).1
      exact ⟨by exact_mod_cast (Nat.prime_of_mem_primesLE hmem).pos,
        (Nat.le_floor_iff (hy _).le).mp (Nat.le_of_mem_primesLE hmem)⟩
    · exact ((div_lt_iff₀ (hy i)).mp (hX _ (hlarge i)).2).le
    · exact ((lt_div_iff₀ (hy (i + 1))).mp (hX _ (hlarge (i + 1))).1).le
  have hsum := sum_le_sum hstep
  rw [sum_const, card_range, nsmul_eq_mul, ← mul_sum, sum_range_sub R] at hsum
  have hn : L / 50 ≤ (n : ℝ) := by
    dsimp [n]
    linarith [Nat.lt_floor_add_one (L / 25)]
  have hbottom : L ^ (0.05 : ℝ) ≤ L / 20 := by
    calc
      _ ≤ √L := by
        rw [sqrt_eq_rpow]
        exact rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      _ ≤ _ := sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
  calc
    _ ≤ R n - R 0 := by
      apply le_of_mul_le_mul_left _ hpos
      refine le_trans ?_ hsum
      linarith only [mul_le_mul_of_nonneg_right hn hδ.le]
    _ = ∑ p ∈ P n \ P 0, (p : ℝ)⁻¹ := (sum_sdiff_eq_sub (hmono (Nat.zero_le n))).symm
    _ ≤ _ := by
      apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => by positivity)
      intro p hp
      obtain ⟨hpn, hp0⟩ := mem_sdiff.mp hp
      obtain ⟨hprime, hg⟩ := mem_filter.mp hpn
      refine mem_filter.mpr ⟨Nat.primesLE_mono (Nat.floor_mono (exp_le_exp.mpr htop)) hprime,
        hg, ?_⟩
      by_contra! hlt
      apply hp0
      refine mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨Nat.le_floor ?_,
        Nat.prime_of_mem_primesLE hprime⟩, hg⟩
      simpa [y] using hlt.le.trans (exp_le_exp.mpr hbottom)

end RootSieve
