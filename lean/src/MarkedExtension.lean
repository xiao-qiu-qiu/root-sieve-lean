import MarkedQ11
import JacobsthalExtension

namespace RootSieve.Marked
open Real Finset Filter Polynomial
open scoped Topology
open Jacobsthal.Denominator (gain depth supply supply_mem)

theorem marks_eq_supply (ell : ℝ) : marks (ell^2) (exp (0.008*ell)) = supply ell := by
  ext p
  rw [mem_marks]
  refine ⟨?_, supply_mem⟩
  rintro ⟨prime, lo, hi⟩
  exact Finset.mem_sdiff.mpr ⟨Jacobsthal.Mertens.through_mem.mpr ⟨prime, hi⟩,
    fun hp => lo.not_ge (Jacobsthal.Mertens.through_mem.mp hp).2⟩

structure Extension (f : ℤ[X]) (a A ell : ℝ) (Y Q : ℕ) (S : Finset ℕ) : Prop where
  positive : ∀ d ∈ S, 0 < g (ratio f) d
  squarefree : ∀ d ∈ S, Squarefree d
  small : ∀ d ∈ S, d < Q
  upperSize : ∀ d ∈ S, (d : ℝ) ≤ exp ((log Y - log Q)/2 + gain ell/2)
  support : ∀ d ∈ S, exp ((log Y - log Q)/2 - A*ell) < d →
    depth ell ≤ ((supply ell).filter (fun p => p ∣ d)).card
  lower : a*((log Y - log Q)/2 + 0.4*gain ell) ≤ ∑ d ∈ S, g (ratio f) d
  upper : (∑ d ∈ S, g (ratio f) d) ≤ a*((log Y - log Q)/2 + gain ell)
  slots : 0 < depth ell
  primes : ∀ p ∈ supply ell, Nat.Prime p ∧ 10 * gain ell < log p ∧
    log p ≤ log Y / (100 * (depth ell : ℝ))

variable {f : ℤ[X]} {a A D : ℝ}

private theorem supply_spacing : ∀ᶠ ell : ℝ in atTop,
    ell^2 ≤ exp (0.008*ell) ∧ 1001 ≤ log (exp (0.008*ell)) - log (ell^2) ∧
      2*(depth ell : ℝ) + 1 ≤ log (exp (0.008*ell)) - log (ell^2) := by
  have slow : Tendsto (fun x : ℝ => log x / x) atTop (𝓝 0) := by
    simpa using (isLittleO_pow_log_id_atTop (n := 1)).tendsto_div_nhds_zero
  filter_upwards [eventually_ge_atTop (200000 : ℝ),
    slow.eventually_le_const (by norm_num : (0 : ℝ) < 0.001)] with ell big tiny
  have ep : 0 < ell := by linarith
  have logSq : log (ell^2) ≤ 0.002 * ell := by
    rw [log_pow, Nat.cast_ofNat]
    linarith only [(div_le_iff₀ ep).mp tiny]
  have hslots : (depth ell : ℝ) ≤ ell / 400 := Nat.floor_le (by positivity)
  rw [log_exp]
  exact ⟨(log_le_iff_le_exp (by positivity)).mp (by linarith), by linarith, by linarith⟩

/-- The H2 sampling boxes can be used inside the labelled prime interval of Q11. -/
theorem extension_exists (hf : NoFixedPrime f) (q1 : BandQ1 (fun p => (rootsAt f p).card))
    (ha : 0 < a) (asym : ∀ t : ℝ, 1 ≤ t → |sqSum (ratio f) (exp t) - a*t| ≤ D)
    (hA : 0 < A) :
    ∀ᶠ ell : ℝ in atTop, ∀ Y Q : ℕ,
      1000 * ell * exp (0.008*ell) ≤ log Y →
      0.36 * log Y ≤ log Q → log Q ≤ 0.365 * log Y →
      ∃ S, Extension f a A ell Y Q S := by
  have grows : Tendsto (fun x : ℝ => x^2) atTop atTop := tendsto_pow_atTop (by decide)
  filter_upwards [grows.eventually (q11 hf q1 ha asym), supply_spacing,
    eventually_ge_atTop (200000 : ℝ), eventually_ge_atTop (20000000*A),
    grows.eventually_ge_atTop (200000000000 * D / a)]
    with ell hq hspace big hA' hD Y Q enough lower upper
  have ep : 0 < ell := by linarith
  have scales : 8 * ell^2 ≤ log Y := by nlinarith [add_one_le_exp (0.008*ell)]
  have height : 0 < log Y := by nlinarith
  let base := (log Y - log Q)/2
  let l := base - A*ell
  let u := base + gain ell/2
  have baseLow : 0.31 * log Y ≤ base := by unfold base; linarith
  have baseHigh : base ≤ 0.32 * log Y := by unfold base; linarith
  have wide : A*ell ≤ gain ell/2 := by
    unfold gain
    linarith only [mul_le_mul_of_nonneg_right hA' ep.le]
  have tiny : gain ell ≤ 0.01 * log Y := by unfold gain; linarith [sq_nonneg ell]
  have fits : 1 + 2 * exp (0.008*ell) ≤ l := by
    have spare := mul_le_mul_of_nonneg_right (show 1000 ≤ 1000 * ell by linarith)
      (exp_pos (0.008*ell)).le
    unfold l
    linarith [add_one_le_exp (0.008*ell)]
  have ordered : l ≤ u := by unfold l u; linarith [mul_pos hA ep]
  have precision : 10000 * D ≤ a*(u-l) := by
    change 200000000000 * D / a ≤ ell^2 at hD
    unfold u l gain
    linarith only [(div_le_iff₀ ha).mp hD, mul_pos ha (mul_pos hA ep)]
  have width : u-l ≤ gain ell := by unfold u l; linarith
  have ht : u < log Q := by unfold u; linarith
  have qp : 0 < (Q : ℝ) :=
    zero_lt_one.trans ((log_pos_iff (Nat.cast_nonneg Q)).mp (by linarith))
  have slots : 0 < depth ell := Nat.le_floor (by push_cast; linarith)
  have result := hq (exp (0.008*ell)) l u base (gain ell) (depth ell)
    hspace.1 fits ordered precision rfl width hspace.2.1 hspace.2.2
  change _ ∧ _ ∧ _ at result
  rw [marks_eq_supply] at result
  let S := chosen (ratio f) (supply ell) l u (depth ell)
  refine ⟨S, fun _ hd => (mem_chosen.mp hd).2.2.1, fun _ hd => (mem_chosen.mp hd).1,
    ?_, fun _ hd => (mem_chosen.mp hd).2.1, fun _ hd => (mem_chosen.mp hd).2.2.2,
    result.2.1, result.2.2, slots, ?_⟩
  · intro d hd
    exact Nat.cast_lt.mp ((mem_chosen.mp hd).2.1.trans_lt ((lt_log_iff_exp_lt qp).mp ht))
  · intro p hp
    obtain ⟨prime, lo, hi⟩ := supply_mem hp
    refine ⟨prime, by unfold gain; nlinarith, ?_⟩
    have dp := Nat.cast_pos (α := ℝ) |>.mpr slots
    have dle : (depth ell : ℝ) ≤ ell/400 := Nat.floor_le (by positivity)
    rw [le_div_iff₀ (by positivity), mul_comm]
    exact (mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ 100 * (depth ell : ℝ))).trans
      ((mul_le_mul_of_nonneg_right (by linarith : 100 * (depth ell : ℝ) ≤ 1000 * ell)
        (exp_pos _).le).trans enough)

end RootSieve.Marked
