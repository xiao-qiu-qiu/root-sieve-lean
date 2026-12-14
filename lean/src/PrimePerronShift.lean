import PrimePerronModel
import H2ANT.PrimeDistribution.TwistedPerron

namespace RootSieve.PrimeSeries
open Finset Real
open H2ANT.DirichletSeries H2ANT.PrimeDistribution
open scoped ArithmeticFunction.vonMangoldt

variable {a : ℕ → ℝ} {N : ℕ} {σ c T B : ℝ}

private theorem series_dom (ha : ∀ n, |a n| ≤ Λ n) (hc : 1 < c) :
    LSeriesSummable (coeff a) c ∧
      ∑' n : ℕ, ‖LSeries.term (coeff a) c n‖ ≤ 4 / (c - 1)^2 := by
  let χ : DirichletCharacter ℂ 1 := 1
  let g (n : ℕ) := χ n * (Λ n : ℂ)
  have hs : LSeriesSummable g c := LSeriesSummable_twist_vonMangoldt χ hc
  have le (n : ℕ) : ‖LSeries.term (coeff a) c n‖ ≤ ‖LSeries.term g c n‖ := by
    by_cases h : n = 0
    · simp [h]
    have unit : χ n = 1 := (congrArg χ (Subsingleton.elim (n : ZMod 1) 1)).trans χ.map_one
    unfold g
    rw [LSeries.term_of_ne_zero h, LSeries.term_of_ne_zero h, norm_div, norm_div,
      coeff, unit, one_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    exact div_le_div_of_nonneg_right (ha n) (norm_nonneg _)
  have summable : LSeriesSummable (coeff a) c := Summable.of_norm_bounded hs.norm le
  exact ⟨summable, (summable.norm.tsum_le_tsum le hs.norm).trans
    (tsum_norm_LSeries_term_twist_le χ hc)⟩

private theorem half_error (ha : ∀ n, |a n| ≤ Λ n) (hN : 2 ≤ N)
    (hc : 1 < c) (hc2 : c ≤ 2) (hT : 2 ≤ T) :
    let x : ℝ := (N : ℝ) + 1/2
    ‖dirichletContourIntegral (coeff a) x c T - ∑ n ∈ Icc 1 N, coeff a n‖ ≤
      (4 / (π * log 2)) * (x ^ c / (T * (c - 1) ^ 2)) +
      (64 / π) * (x * (log (2*x)) ^ 2 / T) := by
  intro x
  have floor : ⌊x⌋₊ = N :=
    (Nat.floor_eq_iff (by unfold x; positivity)).mpr ⟨by unfold x; linarith, by unfold x; linarith⟩
  obtain ⟨sum, bound⟩ := series_dom ha hc
  have small (n : ℕ) (hn : n ∈ Icc 1 (2*N+1)) : ‖coeff a n‖ ≤ log (2*x) := by
    rw [coeff, Complex.norm_real, Real.norm_eq_abs]
    refine ((ha n).trans ArithmeticFunction.vonMangoldt_le_log).trans
      (log_le_log (Nat.cast_pos.mpr (mem_Icc.mp hn).1) ?_)
    have high : (n : ℝ) ≤ 2 * N + 1 := by exact_mod_cast (mem_Icc.mp hn).2
    unfold x
    linarith
  have h := perron_halfInteger_log_error_le hN hc hc2 hT sum bound small
  dsimp only at h
  rw [floor] at h
  exact h

theorem shift_bound (ha : ∀ n, |a n| ≤ Λ n) (hN : 2 ≤ N)
    (hs : 0 < σ) (hsc : σ ≤ c) (hc : 1 < c) (hc2 : c ≤ 1.5) (hT : 2 ≤ T)
    (hb : 0 ≤ B) {F : ℂ → ℂ}
    (right : ∀ s : ℂ, 1 < s.re → s.re ≤ 2 → LSeries (coeff a) s = F s)
    (rect : ∀ z : ℂ, σ ≤ z.re → z.re ≤ 1.5 → |z.im| ≤ T →
      DifferentiableAt ℂ F z ∧ ‖F z‖ ≤ B) :
    let x : ℝ := (N : ℝ) + 1 / 2
    |∑ n ∈ Icc 1 N, a n| ≤
      (√2 / π) * B * x ^ σ * log (1 + T / σ) + ((c - σ) / (π*T)) * B * x ^ c +
        ((4 / (π * log 2)) * (x ^ c / (T * (c - 1) ^ 2)) +
          (64 / π) * (x * (log (2*x)) ^ 2 / T)) := by
  intro x
  have hx : 1 ≤ x := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    unfold x
    linarith
  have pos : 0 < T := by linarith
  have edge (u t : ℝ) (lo : σ ≤ u) (hi : u ≤ c) (ht : |t| ≤ T) :
      ‖F (atHeight u t)‖ ≤ B :=
    (rect _ (by simpa using lo) (by simpa using hi.trans hc2) (by simpa using ht)).2
  have shift := norm_dirichletContourIntegral_le_of_rectangle (a := coeff a)
    (F := F) hx hs hsc pos hb hb
    (fun z hz => (rect z hz.1.1 (hz.1.2.trans hc2) (abs_le.mpr hz.2)).1.differentiableWithinAt)
    (fun t => right (atHeight c t) (by simpa using hc) (by rw [realPart]; linarith))
    (fun t ht => edge σ t le_rfl hsc (abs_le.mpr ht))
    (fun u hu => edge u T hu.1 hu.2 (abs_of_pos pos).le)
    (fun u hu => edge u (-T) hu.1 hu.2 (by rw [abs_neg, abs_of_pos pos]))
  let J := dirichletContourIntegral (coeff a) x c T
  have tri := norm_sub_le J (J - ∑ n ∈ Icc 1 N, coeff a n)
  rw [sub_sub_cancel] at tri
  have result := tri.trans (add_le_add shift (half_error ha hN hc (by linarith) hT))
  simpa only [coeff, ← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs] using result

end RootSieve.PrimeSeries
