import ColourBand

namespace RootSieve
open Real Finset Filter Polynomial
open scoped Classical

def bad (S : Finset (ℕ × ℤ)) (p : ℕ) : Prop :=
  ∃ j ∈ S, ∃ k ∈ S, j ≠ k ∧ (p : ℤ) ∣ ((j.1 : ℤ) * k.2 - (k.1 : ℤ) * j.2)

private theorem divisor_count {L : ℝ} (hl : 0 < L) {d : ℤ} (hd : d ≠ 0)
    (small : (d.natAbs : ℝ) ≤ exp (2*L)) :
    ((Signed.band (0.27*L) (0.28*L)).filter (fun p : ℕ => (p : ℤ) ∣ d)).card ≤ 8 := by
  let P := (Signed.band (0.27*L) (0.28*L)).filter (fun p : ℕ => (p : ℤ) ∣ d)
  have pos := Int.natAbs_pos.mpr hd
  have sub : P ⊆ d.natAbs.primeFactors := by
    intro p hp
    obtain ⟨mem, dvd⟩ := mem_filter.mp hp
    exact (Signed.mem_band.mp mem).1.mem_primeFactors (Int.natCast_dvd.mp dvd) pos.ne'
  have divides := dvd_trans (prod_dvd_prod_of_subset _ _ (fun p => p) sub)
    (Nat.prod_primeFactors_dvd _)
  have upper : (∏ p ∈ P, (p : ℝ)) ≤ exp (2 * L) := by
    rw [← Nat.cast_prod]
    exact (Nat.cast_le.mpr (Nat.le_of_dvd pos divides)).trans small
  have lower : exp ((P.card : ℝ) * (0.27 * L)) ≤ ∏ p ∈ P, (p : ℝ) := by
    rw [exp_nat_mul, ← prod_const]
    apply Finset.prod_le_prod₀ (fun _ _ => (exp_pos _).le)
    intro p hp
    obtain ⟨prime, lo, _⟩ := Signed.mem_band.mp (mem_filter.mp hp).1
    exact (le_log_iff_exp_le (by exact_mod_cast prime.pos : 0 < (p : ℝ))).mp lo
  have size := exp_le_exp.mp (lower.trans upper)
  have bound : (P.card : ℝ) ≤ 8 := by
    apply le_of_mul_le_mul_right _ hl
    linarith only [size, hl]
  exact_mod_cast bound

theorem collision_estimate : ∀ᶠ L : ℝ in atTop, ∀ S : Finset (ℕ × ℤ),
    (S.card : ℝ) ≤ exp (L/100) →
    (∀ j ∈ S, ∀ k ∈ S, j ≠ k → ((j.1 : ℤ)*k.2 - (k.1 : ℤ)*j.2) ≠ 0 ∧
      (((j.1 : ℤ)*k.2 - (k.1 : ℤ)*j.2).natAbs : ℝ) ≤ exp (2*L)) →
    (∑ p ∈ (Signed.band (0.27*L) (0.28*L)).filter (bad S), 1/(p : ℝ)) ≤ exp (-0.2*L) := by
  filter_upwards [eventually_ge_atTop (160 : ℝ)] with L hL S size det
  have hl : 0 < L := by linarith
  let P := Signed.band (0.27*L) (0.28*L)
  let A (j k : ℕ × ℤ) := P.filter (fun p : ℕ => j ≠ k ∧
    (p : ℤ) ∣ ((j.1 : ℤ) * k.2 - (k.1 : ℤ) * j.2))
  have count (j : ℕ × ℤ) (hj : j ∈ S) (k : ℕ × ℤ) (hk : k ∈ S) : (A j k).card ≤ 8 := by
    by_cases eq : j = k
    · simp [A, eq]
    obtain ⟨nz, bound⟩ := det j hj k hk eq
    refine (card_le_card ?_).trans (divisor_count hl nz bound)
    intro p hp
    obtain ⟨mem, _, dvd⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem, dvd⟩
  have sub : P.filter (bad S) ⊆ S.biUnion (fun j => S.biUnion (A j)) := by
    intro p hp
    obtain ⟨mem, j, hj, k, hk, ne, dvd⟩ := mem_filter.mp hp
    exact mem_biUnion.mpr ⟨j, hj, mem_biUnion.mpr ⟨k, hk, mem_filter.mpr ⟨mem, ne, dvd⟩⟩⟩
  have num : (P.filter (bad S)).card ≤ S.card * (S.card * 8) := by
    refine (card_le_card sub).trans (card_biUnion_le.trans ?_)
    calc
      _ ≤ ∑ _j ∈ S, ∑ _k ∈ S, 8 := by
        exact sum_le_sum fun j hj => card_biUnion_le.trans (sum_le_sum (count j hj))
      _ = _ := by simp
  have c8 : 8 ≤ exp (0.05 * L) := by linarith [add_one_le_exp (0.05 * L)]
  calc
    _ ≤ ∑ _p ∈ P.filter (bad S), 1 / exp (0.27 * L) := by
      apply sum_le_sum
      intro p hp
      obtain ⟨pr, lo, _⟩ := Signed.mem_band.mp (mem_filter.mp hp).1
      have pp : 0 < (p : ℝ) := by exact_mod_cast pr.pos
      exact one_div_le_one_div_of_le (exp_pos _) ((le_log_iff_exp_le pp).mp lo)
    _ = ((P.filter (bad S)).card : ℝ) / exp (0.27 * L) := by
      rw [sum_const, nsmul_eq_mul, ← mul_div_assoc, mul_one]
    _ ≤ exp (L/100) * (exp (L/100) * exp (0.05 * L)) / exp (0.27 * L) := by
      apply div_le_div_of_nonneg_right _ (exp_pos _).le
      refine (Nat.cast_le.mpr num).trans ?_
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat]
      gcongr
    _ = _ := by rw [← exp_add, ← exp_add, ← exp_sub]; congr 1; ring

theorem unambiguous_band {f : ℤ[X]} (hf : NoFixedPrime f)
    (q1 : BandQ1 (fun p => (rootsAt f p).card)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ L : ℝ in atTop, ∀ S : Finset (ℕ × ℤ),
      (S.card : ℝ) ≤ exp (L/100) →
      (∀ j ∈ S, ∀ k ∈ S, j ≠ k → ((j.1 : ℤ)*k.2 - (k.1 : ℤ)*j.2) ≠ 0 ∧
        (((j.1 : ℤ)*k.2 - (k.1 : ℤ)*j.2).natAbs : ℝ) ≤ exp (2*L)) →
      δ ≤ ∑ p ∈ (Signed.band (0.27*L) (0.28*L)).filter
        (fun p => 1 ≤ (rootsAt f p).card ∧ ¬ bad S p), 1 / (p : ℝ) := by
  obtain ⟨δ, hd, mass⟩ := labelled_band hf q1 (by norm_num : (0 : ℝ) < 0.27)
    (by norm_num : (0.27 : ℝ) < 0.28)
  have decay : Tendsto (fun L : ℝ => exp (-0.2 * L)) atTop (nhds 0) :=
    tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by norm_num : (-0.2 : ℝ) < 0))
  refine ⟨δ / 2, by positivity, ?_⟩
  filter_upwards [mass, collision_estimate, decay.eventually_le_const (half_pos hd)]
    with L lower collision small S size det
  let P := Signed.band (0.27*L) (0.28*L)
  let Q := P.filter (fun p => 1 ≤ (rootsAt f p).card)
  have loss : (∑ p ∈ Q.filter (bad S), 1 / (p : ℝ)) ≤ δ / 2 := by
    refine le_trans ?_ ((collision S size det).trans small)
    exact sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ (filter_subset _ _))
      (fun _ _ _ => by positivity)
  have split := sum_filter_add_sum_filter_not Q (bad S) (fun p => 1 / (p : ℝ))
  rw [← filter_filter]
  change δ / 2 ≤ ∑ p ∈ Q.filter (fun p => ¬ bad S p), 1 / (p : ℝ)
  change δ ≤ ∑ p ∈ Q, 1 / (p : ℝ) at lower
  linarith only [lower, loss, split]

end RootSieve
