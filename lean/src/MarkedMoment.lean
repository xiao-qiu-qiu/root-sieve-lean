import MarkedShell

namespace RootSieve.Marked
open Real Finset
noncomputable section

/- Weighted version of the expansion in JacobsthalDivisorMoment. -/
def hits (P : Finset ℕ) (n : ℕ) : ℝ := (P.filter fun p => p ∣ n).card
def load (w : ℕ → ℝ) (P : Finset ℕ) := ∑ p ∈ P, w p
def bad (P : Finset ℕ) (l u : ℝ) (h : ℕ) := (shell l u).filter fun n => hits P n < h

structure Setup (w : ℕ → ℝ) (P : Finset ℕ) (a D l u ε : ℝ) : Prop where
  nonneg : ∀ p, 0 ≤ w p
  asym : ∀ t : ℝ, 1 ≤ t → |sqSum w (exp t) - a*t| ≤ D
  lower : 1 ≤ l
  order : l ≤ u
  prime : ∀ p ∈ P, Nat.Prime p
  fit : ∀ p ∈ P, 1 + 2 * log p ≤ l
  small : ∀ p ∈ P, w p ≤ ε

variable {w : ℕ → ℝ} {P : Finset ℕ} {l u a D ε : ℝ}

theorem hits_sum (P : Finset ℕ) (n : ℕ) :
    hits P n = ∑ p ∈ P, if p ∣ n then (1 : ℝ) else 0 := by
  rw [← sum_filter]
  simp [hits]

theorem Setup.mass_upper (s : Setup w P a D l u ε) : mass w l u ≤ a*(u-l) + 2*D := by
  linarith only [(abs_le.mp (mass_error s.asym s.lower s.order)).2]

theorem Setup.upper_nonneg (s : Setup w P a D l u ε) : 0 ≤ a*(u-l) + 2*D :=
  le_trans (sum_nonneg fun n _ => g_nonneg s.nonneg n) s.mass_upper

theorem Setup.first (s : Setup w P a D l u ε) :
    (a*(u-l) - (2*D + 2*ε*(a*(u-l) + 2*D))) * load w P ≤
      ∑ n ∈ shell l u, g w n * hits P n := by
  simp only [hits_sum, mul_sum, load]
  rw [sum_comm (s := shell l u)]
  apply sum_le_sum
  intro p hp
  have prime := s.prime p hp
  have h := multiples_error s.nonneg s.asym s.order prime prime prime.squarefree
    (dvd_mul_right _ _) (by rw [max_self]; linarith [s.fit p hp])
  rw [g_prime w prime] at h
  have err := mul_le_mul_of_nonneg_right (add_le_add (s.small p hp) (s.small p hp)) s.upper_nonneg
  simp only [mul_ite, mul_one, mul_zero, ← sum_filter]
  change _ ≤ multiples w l u p
  linarith only [(abs_le.mp h).1, mul_le_mul_of_nonneg_left err (s.nonneg p)]

theorem Setup.pair (s : Setup w P a D l u ε) {p q : ℕ} (hp : p ∈ P) (hq : q ∈ P) :
    (∑ n ∈ shell l u, g w n *
      ((if p ∣ n then (1 : ℝ) else 0) * (if q ∣ n then (1 : ℝ) else 0))) ≤
      (a*(u-l) + 2*D) * (w p * w q + if p = q then w p else 0) := by
  have pp := s.prime p hp
  have pq := s.prime q hq
  by_cases same : p = q
  · subst q
    have lp := log_nonneg (by exact_mod_cast pp.one_le : (1 : ℝ) ≤ p)
    have h := multiples_upper s.nonneg s.asym s.order pp.squarefree (by linarith [s.fit p hp])
    rw [g_prime w pp, mul_comm] at h
    rw [ite_eq_left rfl]
    refine le_trans (b := multiples w l u p) (le_of_eq ?_) (h.trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (mul_self_nonneg _)) s.upper_nonneg))
    rw [multiples, sum_filter]
    exact sum_congr rfl fun n _ => by split_ifs <;> simp
  · have cop := (Nat.coprime_primes pp pq).mpr same
    have fit : 1 + log ((p*q : ℕ) : ℝ) ≤ l := by
      rw [Nat.cast_mul, log_mul (by exact_mod_cast pp.ne_zero) (by exact_mod_cast pq.ne_zero)]
      linarith only [s.fit p hp, s.fit q hq]
    have h := multiples_upper s.nonneg s.asym s.order
      (Nat.squarefree_mul_iff.mpr ⟨cop, pp.squarefree, pq.squarefree⟩) fit
    rw [g_mul w pp.ne_zero pq.ne_zero cop, g_prime w pp, g_prime w pq, mul_comm (w p * w q)] at h
    rw [ite_eq_right same, add_zero]
    refine le_trans (le_of_eq ?_) h
    rw [multiples, sum_filter]
    apply sum_congr rfl
    intro n _
    have both : p*q ∣ n ↔ p ∣ n ∧ q ∣ n :=
      ⟨fun hit => ⟨(dvd_mul_right _ _).trans hit, (dvd_mul_left _ _).trans hit⟩,
        fun hit => cop.mul_dvd_of_dvd_of_dvd hit.1 hit.2⟩
    by_cases h1 : p ∣ n <;> by_cases h2 : q ∣ n <;> simp [both, h1, h2]

theorem Setup.second (s : Setup w P a D l u ε) :
    (∑ n ∈ shell l u, g w n * hits P n ^ 2) ≤
      (a*(u-l) + 2*D) * (load w P ^ 2 + load w P) := by
  simp only [hits_sum, sq, sum_mul_sum]
  simp only [mul_sum]
  rw [sum_comm (s := shell l u)]
  calc
    _ ≤ ∑ p ∈ P, ∑ q ∈ P, (a*(u-l) + 2*D) *
        (w p * w q + if p = q then w p else 0) := by
      apply sum_le_sum
      intro p hp
      rw [sum_comm]
      exact sum_le_sum fun q hq => s.pair hp hq
    _ = _ := by
      simp only [← mul_sum, sum_add_distrib, sum_ite_eq, sum_ite_mem, inter_self, load]
      rw [← sum_mul]

theorem Setup.variance (s : Setup w P a D l u ε) :
    (∑ n ∈ shell l u, g w n * (hits P n - load w P) ^ 2) ≤
      (a*(u-l) + 2*D) * load w P + (8*D + 4*ε*(a*(u-l) + 2*D)) * load w P ^ 2 := by
  have pos : 0 ≤ load w P := sum_nonneg fun p _ => s.nonneg p
  have expand (n : ℕ) : g w n * (hits P n - load w P) ^ 2 =
      g w n * hits P n ^ 2 - g w n * hits P n * (2 * load w P) + g w n * load w P ^ 2 := by ring
  simp only [expand, sum_add_distrib, sum_sub_distrib, ← sum_mul]
  have m := s.mass_upper
  unfold mass at m
  linarith only [s.second, mul_le_mul_of_nonneg_right s.first (by positivity : 0 ≤ 2 * load w P),
    mul_le_mul_of_nonneg_right m (sq_nonneg (load w P))]

theorem Setup.discard (s : Setup w P a D l u ε) (h : ℕ) (gap : (h : ℝ) ≤ load w P / 2) :
    (∑ n ∈ bad P l u h, g w n) * (load w P / 2) ^ 2 ≤
      (a*(u-l) + 2*D) * load w P + (8*D + 4*ε*(a*(u-l) + 2*D)) * load w P ^ 2 := by
  rw [sum_mul]
  refine le_trans ?_ s.variance
  calc
    _ ≤ ∑ n ∈ bad P l u h, g w n * (hits P n - load w P) ^ 2 := by
      refine sum_le_sum fun n hn => mul_le_mul_of_nonneg_left ?_ (g_nonneg s.nonneg n)
      rw [sub_sq_comm]
      exact pow_le_pow_left₀ (by linarith [Nat.cast_nonneg (α := ℝ) h])
        (by linarith [(mem_filter.mp hn).2]) _
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun n _ _ => mul_nonneg (g_nonneg s.nonneg n) (sq_nonneg _))

end
end RootSieve.Marked
