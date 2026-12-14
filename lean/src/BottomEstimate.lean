import SmallDecay
import SmallSieve
import RealFrame
import ProductLimit

namespace RootSieve.Signed
open Finset Real Polynomial Filter

theorem bottom_grows : Tendsto bottom atTop atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [bottom_square, eventually_ge_atTop (b ^ 2)] with h hb hl
  nlinarith [hb.1, hb.2]

theorem density_sum {f : ℤ[X]} (hf : NoFixedPrime f)
    (q1 : BandQ1 (fun p => (rootsAt f p).card)) : ∀ᶠ h : ℝ in atTop,
      ∑ p ∈ Nat.primesBelow ⌈exp (bottom h)⌉₊, density f p ≤ 2 * log h := by
  obtain ⟨C, _, hC⟩ := band_mass _ f.natDegree (fun _ hp => (local_bounds hf hp).1) q1 0
  obtain ⟨u, est, up⟩ := (hC.and (eventually_ge_atTop (1 : ℝ))).exists
  let F (s : ℝ) := ∑ p ∈ Nat.primesBelow ⌈exp s⌉₊, density f p
  filter_upwards [bottom_grows.eventually_ge_atTop u, tendsto_log_atTop.eventually_ge_atTop
    (F u + C), tendsto_log_atTop.eventually_ge_atTop 1, eventually_gt_atTop (0 : ℝ)]
    with h hu hs hl hp
  have split : F (bottom h) = F u + ∑ p ∈ band u (bottom h), density f p := by
    have eq : Nat.primesBelow ⌈exp (bottom h)⌉₊ =
        Nat.primesBelow ⌈exp u⌉₊ ∪ band u (bottom h) := by
      ext p
      have le := Nat.ceil_mono (exp_le_exp.mpr hu)
      simp only [Nat.mem_primesBelow, mem_union, band, mem_filter, mem_Ico]
      grind
    unfold F
    rw [eq, sum_union]
    exact disjoint_left.mpr fun _ h1 h2 =>
      (Nat.lt_of_mem_primesBelow h1).not_ge (mem_Ico.mp (mem_filter.mp h2).1).1
  have e := (abs_le.mp (est _ hu)).2
  rw [pow_zero, div_one] at e
  have bh : bottom h ≤ h := div_le_self hp.le (by linarith : 1 ≤ 1000 * log h)
  have logs := log_le_log (zero_lt_one.trans_le (up.trans hu)) bh
  change F (bottom h) ≤ _
  rw [split, band_eq]
  unfold density
  linarith only [e, hs, logs, log_nonneg up]

theorem bottom_estimate {f : ℤ[X]} (hf : NoFixedPrime f)
    (q1 : BandQ1 (fun p => (rootsAt f p).card)) :
    ∀ᶠ h : ℝ in atTop, ∀ (R : Table) (m : ℕ), Full f R → RealFrame m h →
      |(count R m (bottom h) : ℝ) - m * productBelow f (bottom h)| ≤
        5 * exp h / h ^ 1600 := by
  filter_upwards [small_decay (f.natDegree + 1) (by simp), density_sum hf q1,
    bottom_square, eventually_gt_atTop (0 : ℝ)] with h s hd hb hp R m full frame
  obtain ⟨hj, h1, h2⟩ := s
  have size : (m : ℝ) ≤ 2 * exp h := by
    linarith only [(abs_le.mp frame.error).2, one_le_exp_iff.mpr hp.le]
  apply (small_sieve hf full m hb.1.le hj).trans
  rw [mul_assoc (2 * (m : ℝ))]
  have hh := (mul_le_mul_of_nonneg_left (exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left hd (by norm_num : (0 : ℝ) ≤ 100))) (by positivity)).trans h2
  have h3 := mul_le_mul (mul_le_mul_of_nonneg_left size (by norm_num : (0 : ℝ) ≤ 2)) hh
    (by positivity) (by positivity)
  apply (add_le_add h1 h3).trans
  exact le_of_eq (by ring)

end RootSieve.Signed
