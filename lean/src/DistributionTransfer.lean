import IdealRoots
import SplitRoots
import ColourBand
import IdealMangoldt
import IdealMangoldtBound

namespace RootSieve
open NumberField Filter Real Finset Polynomial

theorem BandQ1.congr_primes {a b : ℕ → ℕ} (ha : BandQ1 a)
    (eq : ∀ᶠ p : ℕ in atTop, p.Prime → b p = a p) : BandQ1 b := by
  obtain ⟨N, same⟩ := eventually_atTop.mp eq
  let diff (p : ℕ) := (b p : ℝ) * log p - (a p : ℝ) * log p
  let D := ∑ p ∈ Nat.primesLE N, diff p
  intro A
  obtain ⟨C, cp, estimate⟩ := ha A
  refine ⟨C + |D|, by positivity, ?_⟩
  filter_upwards [estimate, eventually_ge_atTop (N : ℝ), eventually_gt_atTop (1 : ℝ),
    (isLittleO_pow_log_id_atTop (n := A)).eventuallyLE] with x h large xp small
  have lp := log_pos xp
  have pos := zero_lt_one.trans xp
  have constant : D = ∑ p ∈ Nat.primesLE ⌊x⌋₊, diff p := by
    refine sum_subset (Nat.primesLE_mono (Nat.le_floor large)) ?_
    intro p hp missing
    have prime := Nat.prime_of_mem_primesLE hp
    have beyond : N ≤ p := le_of_not_ge fun le => missing (Nat.mem_primesLE.mpr ⟨le, prime⟩)
    simp [diff, same p beyond prime]
  have slow : log x ^ A ≤ x := by
    simpa only [id_eq, Real.norm_of_nonneg (pow_nonneg lp.le A),
      Real.norm_of_nonneg pos.le] using small
  have extra : |D| ≤ |D| * x / log x ^ A := by
    rw [le_div_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left slow (abs_nonneg _)
  unfold diff at constant
  rw [sum_sub_distrib] at constant
  rw [add_mul, add_div, add_comm (C * x / _)]
  refine le_trans ?_ (add_le_add extra h)
  rw [constant]
  exact abs_sub_le _ _ _

theorem ideals_le_degree (K : Type) [Field K] [NumberField K] {p : ℕ} (hp : p.Prime) :
    ideals K p ≤ Module.finrank ℚ K := by
  have h := psiCoeff_le_vonMangoldt K p
  rw [psiCoeff_prime K hp, ArithmeticFunction.vonMangoldt_apply_prime hp] at h
  exact Nat.cast_le.mp ((mul_le_mul_iff_left₀ (log_pos (Nat.one_lt_cast.mpr hp.one_lt))).mp h)

private theorem dense_split {f : ℤ[X]} (K : Type) [Field K] [NumberField K]
    (q1 : BandQ1 (ideals K))
    (enough : ∀ᶠ p : ℕ in atTop, p.Prime → 0 < ideals K p → 2 ≤ (rootsAt f p).card) :
    DenseChoices f := by
  obtain ⟨N, good⟩ := eventually_atTop.mp enough
  obtain ⟨C, _, estimate⟩ := band_mass (ideals K) (Module.finrank ℚ K)
    (fun _ hp => ideals_le_degree K hp) q1 1
  let gap := log 0.26 - log 0.25
  have gp : 0 < gap := sub_pos.mpr (log_lt_log (by norm_num) (by norm_num))
  have grow : Tendsto (fun L : ℝ => 0.25 * L) atTop atTop :=
    tendsto_id.const_mul_atTop (by norm_num)
  have deg : 0 < (Module.finrank ℚ K : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  refine ⟨gap / 2 / Module.finrank ℚ K, by positivity, ?_⟩
  filter_upwards [grow.eventually estimate, eventually_gt_atTop (0 : ℝ),
    grow.eventually_ge_atTop (C / (gap / 2)), grow.eventually_ge_atTop (N : ℝ)]
    with L mass lp high cutoff
  have err : C / (0.25 * L) ≤ gap / 2 := by
    rw [div_le_iff₀ (by positivity), mul_comm]
    exact (div_le_iff₀ (by positivity)).mp high
  have h := (abs_le.mp (mass (0.26 * L) (by linarith))).1
  rw [← Signed.band_eq, pow_one, log_mul (by norm_num : (0.26 : ℝ) ≠ 0) lp.ne',
    log_mul (by norm_num : (0.25 : ℝ) ≠ 0) lp.ne'] at h
  rw [div_le_iff₀ deg, mul_comm, mul_sum, sum_filter]
  unfold gap at *
  refine le_trans (by linarith only [h, err] :
    (log 0.26 - log 0.25) / 2 ≤
      ∑ p ∈ Signed.band (0.25*L) (0.26*L), (ideals K p : ℝ) / p) ?_
  apply sum_le_sum
  intro p hp
  obtain ⟨prime, above, _⟩ := Signed.mem_band.mp hp
  have large : N ≤ p := Nat.cast_le.mp (cutoff.trans (above.trans (log_le_self (Nat.cast_nonneg p))))
  split
  · rw [← mul_div_assoc, mul_one]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (ideals_le_degree K prime)) (Nat.cast_nonneg p)
  · rename_i few
    have zero : ideals K p = 0 := Nat.eq_zero_of_not_pos (fun pos => few (good p large prime pos))
    simp [zero]

theorem distribution_of_ideals
    (h : ∀ (K : Type) [Field K] [NumberField K], BandQ1 (ideals K))
    {f : ℤ[X]} (irr : Irreducible (f.map (Int.castRingHom ℚ))) (deg : 2 ≤ f.natDegree) :
    BandQ1 (fun p => (rootsAt f p).card) ∧ DenseChoices f := by
  constructor
  · obtain ⟨K, _, _, same⟩ := ideal_roots irr deg
    exact (h K).congr_primes same
  · obtain ⟨K, _, _, enough⟩ := split_roots irr deg
    exact dense_split K (h K) enough

end RootSieve
