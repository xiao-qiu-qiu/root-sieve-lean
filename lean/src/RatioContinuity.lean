import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.UniformSpace.UniformApproximation
import Mathlib.Topology.Algebra.InfiniteSum.Real

namespace RootSieve
open Finset Filter Real
open scoped Topology

private theorem log_damping {x q : ℝ} (hx : 0 ≤ x) (hq : 0 ≤ q) (hq1 : q ≤ 1) :
    |log (1 + x * q) - q * log (1 + x)| ≤ x ^ 2 := by
  have approx (y : ℝ) (hy : 0 ≤ y) : y - y ^ 2 ≤ log (1 + y) ∧ log (1 + y) ≤ y := by
    have hp : 0 < 1 + y := by positivity
    have bound : (1 + y)⁻¹ ≤ 1 - y + y ^ 2 := by
      rw [inv_le_iff_one_le_mul₀ hp]
      nlinarith only [pow_nonneg hy 3]
    constructor
    · linarith [one_sub_inv_le_log_of_pos hp]
    · linarith [log_le_sub_one_of_pos hp]
  have base := approx x hx
  have scaled := approx (x * q) (mul_nonneg hx hq)
  rw [abs_le]
  constructor
  · have hh := pow_le_pow_left₀ (mul_nonneg hx hq) (mul_le_of_le_one_right hx hq1) 2
    linarith only [hh, scaled.1, mul_le_mul_of_nonneg_left base.2 hq]
  · linarith only [scaled.2, mul_le_mul_of_nonneg_left base.1 hq,
      mul_le_of_le_one_left (sq_nonneg x) hq1]

/-- Discrete partial summation with an absolutely summable perturbation of each increment. -/
private theorem damped_tail (a b q E : ℕ → ℝ) {m n : ℕ} {δ : ℝ} (hd : 0 < δ) (hmn : m ≤ n)
    (ha : ∀ k ≥ m, |a k - a m| ≤ δ) (hq : ∀ k, 0 ≤ q k ∧ q k ≤ 1)
    (mono : ∀ k, q (k + 1) ≤ q k)
    (inc : ∀ k, |b (k + 1) - b k - q k * (a (k + 1) - a k)| ≤ E (k + 1) - E k) :
    |b n - b m| ≤ δ + (E n - E m) := by
  have step : |b n - b m - q n * (a n - a m)| ≤ (q m - q n) * δ + (E n - E m) := by
    induction n, hmn using Nat.le_induction with
    | base => simp
    | succ n hmn ih =>
      have correction := mul_le_mul_of_nonneg_left (ha (n + 1) (by omega)) (sub_nonneg.mpr (mono n))
      rw [abs_le] at ih ⊢
      have hi := abs_le.mp (inc n)
      have pos := mul_le_mul_of_nonneg_left (le_abs_self (a (n + 1) - a m))
        (sub_nonneg.mpr (mono n))
      have neg := mul_le_mul_of_nonneg_left (neg_le_abs (a (n + 1) - a m))
        (sub_nonneg.mpr (mono n))
      constructor <;> linarith only [ih, hi, correction, pos, neg]
  have rest : |q n * (a n - a m)| ≤ q n * δ := by
    rw [abs_mul, abs_of_nonneg (hq n).1]
    exact mul_le_mul_of_nonneg_left (ha n hmn) (hq n).1
  rw [abs_le] at step rest ⊢
  constructor <;> linarith only [step, rest, mul_le_of_le_one_left hd.le (hq m).2]

private noncomputable def ratioSum (w v : ℕ → ℝ) (N : ℕ) (s : ℝ) :=
  ∑ p ∈ Nat.primesBelow N, (log (1 + w p * exp (-s * log p)) - log (1 + v p * exp (-s * log p)))

private theorem ratio_tail (w v : ℕ → ℝ) (hw : ∀ p, 0 ≤ w p) (hv : ∀ p, 0 ≤ v p)
    {m n : ℕ} {δ s : ℝ} (hd : 0 < δ) (hs : 0 ≤ s) (hmn : m ≤ n)
    (h : ∀ k ≥ m, |ratioSum w v k 0 - ratioSum w v m 0| ≤ δ) :
    |ratioSum w v n s - ratioSum w v m s| ≤ δ +
      ((∑ p ∈ range n, (w p ^ 2 + v p ^ 2)) - ∑ p ∈ range m, (w p ^ 2 + v p ^ 2)) := by
  let q (p : ℕ) := exp (-s * log p)
  have hq (k : ℕ) : 0 ≤ q k ∧ q k ≤ 1 :=
    ⟨(exp_pos _).le, exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs)
      (log_natCast_nonneg k))⟩
  apply damped_tail (fun k => ratioSum w v k 0) (fun k => ratioSum w v k s) q
    (fun k => ∑ p ∈ range k, (w p ^ 2 + v p ^ 2)) hd hmn h hq
  · intro k
    apply exp_le_exp.mpr
    apply mul_le_mul_of_nonpos_left _ (neg_nonpos.mpr hs)
    by_cases hk : k = 0
    · simp [hk]
    exact log_le_log (by positivity) (by exact_mod_cast Nat.le_succ k)
  · intro k
    rw [sum_range_succ, add_sub_cancel_left]
    by_cases hk : k.Prime
    · simp only [ratioSum, Nat.primesBelow_succ, hk, ite_true, sum_insert (Nat.notMem_primesBelow k),
        add_sub_cancel_right, neg_zero, zero_mul, exp_zero, mul_one]
      have hw' := abs_le.mp (log_damping (hw k) (hq k).1 (hq k).2)
      have hv' := abs_le.mp (log_damping (hv k) (hq k).1 (hq k).2)
      unfold q at *
      rw [abs_le]
      constructor <;> linarith only [hw', hv']
    · simp only [ratioSum, Nat.primesBelow_succ, hk, ite_false, sub_self, mul_zero, abs_zero]
      positivity

theorem ratio_continuity (w v : ℕ → ℝ) (hw : ∀ p, 0 ≤ w p) (hv : ∀ p, 0 ≤ v p)
    (sw : Summable (fun p => w p ^ 2)) (sv : Summable (fun p => v p ^ 2)) {L : ℝ}
    (hL : Tendsto (fun N : ℕ => ∑ p ∈ Nat.primesBelow N, (log (1 + w p) - log (1 + v p)))
      atTop (𝓝 L)) :
    ∃ F : ℝ → ℝ, (∀ s : ℝ, 0 < s → Tendsto (fun N : ℕ => ∑ p ∈ Nat.primesBelow N,
      (log (1 + w p * exp (-s * log p)) - log (1 + v p * exp (-s * log p)))) atTop (𝓝 (F s))) ∧
      Tendsto F (𝓝[>] 0) (𝓝 L) := by
  have zero : Tendsto (fun k => ratioSum w v k 0) atTop (𝓝 L) := by simpa [ratioSum] using hL
  have uniform : UniformCauchySeqOn (ratioSum w v) atTop (Set.Ici 0) := by
    apply Metric.uniformCauchySeqOn_iff.mpr
    intro ε hε
    have hd : 0 < ε / 2 := by positivity
    obtain ⟨M, hm⟩ := Metric.cauchySeq_iff.mp zero.cauchySeq (ε / 2) hd
    obtain ⟨N, hn⟩ := Metric.cauchySeq_iff.mp (sw.add sv).hasSum.tendsto_sum_nat.cauchySeq (ε / 2) hd
    have ordered (m n : ℕ) (hm' : max M N ≤ m) (hmn : m ≤ n) (s : ℝ) (hs : 0 ≤ s) :
        dist (ratioSum w v n s) (ratioSum w v m s) < ε := by
      have start := (max_le_iff.mp hm')
      have tails (k : ℕ) (hk : m ≤ k) := hm k (start.1.trans hk) m start.1
      have squares := hn n (start.2.trans hmn) m start.2
      simp only [Real.dist_eq] at tails squares ⊢
      exact (ratio_tail w v hw hv hd hs hmn (fun k hk => (tails k hk).le)).trans_lt
        (by linarith only [(abs_lt.mp squares).2])
    refine ⟨max M N, fun m hm' n hn' s hs => ?_⟩
    rcases le_total n m with le | le
    · exact ordered n m hn' le s hs
    · rw [dist_comm]
      exact ordered m n hm' le s hs
  let F (s : ℝ) := limUnder atTop (fun k => ratioSum w v k s)
  have lim : TendstoUniformlyOn (ratioSum w v) F atTop (Set.Ici 0) :=
    uniform.tendstoUniformlyOn_of_tendsto fun _ hs => (uniform.cauchySeq hs).tendsto_limUnder
  have cont : ContinuousOn F (Set.Ici 0) := by
    apply lim.continuousOn
    apply Eventually.frequently
    apply Eventually.of_forall
    intro n
    apply Continuous.continuousOn
    unfold ratioSum
    apply continuous_finsetSum
    intro p _
    have h1 (s : ℝ) : 0 < 1 + w p * exp (-s * log p) := by have := hw p; positivity
    have h2 (s : ℝ) : 0 < 1 + v p * exp (-s * log p) := by have := hv p; positivity
    exact (Continuous.log (by fun_prop) fun s => (h1 s).ne').sub
      (Continuous.log (by fun_prop) fun s => (h2 s).ne')
  have h0 : F 0 = L := tendsto_nhds_unique (lim.tendsto_at (Set.self_mem_Ici)) zero
  refine ⟨F, fun _ hs => lim.tendsto_at hs.le, ?_⟩
  rw [← h0]
  exact (cont 0 Set.self_mem_Ici).mono Set.Ioi_subset_Ici_self

end RootSieve
