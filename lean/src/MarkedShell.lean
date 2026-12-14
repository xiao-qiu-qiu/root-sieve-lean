import Convolution

namespace RootSieve.Marked
open Finset Real
noncomputable section

def shell (l u : ℝ) := (Ioc ⌊exp l⌋₊ ⌊exp u⌋₊).filter Squarefree
def g (w : ℕ → ℝ) (n : ℕ) := ∏ p ∈ n.primeFactors, w p
def mass (w : ℕ → ℝ) (l u : ℝ) := ∑ n ∈ shell l u, g w n
def multiples (w : ℕ → ℝ) (l u : ℝ) (d : ℕ) :=
  ∑ n ∈ shell l u with d ∣ n, g w n

variable {w : ℕ → ℝ} {l u a D : ℝ} {p q d n : ℕ}

theorem g_nonneg (hw : ∀ p, 0 ≤ w p) (n : ℕ) : 0 ≤ g w n :=
  prod_nonneg fun p _ => hw p

theorem g_prime (w : ℕ → ℝ) (hp : p.Prime) : g w p = w p := by
  rw [g, hp.primeFactors, prod_singleton]

theorem g_mul (w : ℕ → ℝ) (hd : d ≠ 0) (hn : n ≠ 0) (cop : d.Coprime n) :
    g w (d * n) = g w d * g w n := by
  rw [g, Nat.primeFactors_mul hd hn, prod_union ((Nat.disjoint_primeFactors hd hn).mpr cop)]
  rfl

theorem mem_shell : n ∈ shell l u ↔ exp l < n ∧ (n : ℝ) ≤ exp u ∧ Squarefree n := by
  rw [shell, mem_filter, mem_Ioc, Nat.floor_lt (exp_pos _).le, Nat.le_floor_iff (exp_pos _).le,
    and_assoc]

theorem mass_eq (w : ℕ → ℝ) (hlu : l ≤ u) : mass w l u = sqSum w (exp u) - sqSum w (exp l) := by
  have sub := filter_subset_filter Squarefree (Icc_subset_Icc_right
    (a := 1) (Nat.floor_mono (exp_le_exp.mpr hlu)))
  rw [sqSum, sqSum, ← sum_sdiff_eq_sub sub]
  apply sum_congr _ (fun _ _ => rfl)
  ext n
  simp only [shell, mem_filter, mem_Ioc, mem_sdiff, mem_Icc]
  by_cases hs : Squarefree n <;> simp [hs]
  omega

theorem mass_error (asym : ∀ t : ℝ, 1 ≤ t → |sqSum w (exp t) - a*t| ≤ D)
    (hl : 1 ≤ l) (hlu : l ≤ u) : |mass w l u - a*(u-l)| ≤ 2*D := by
  rw [mass_eq w hlu, abs_le]
  obtain ⟨h1, h2⟩ := abs_le.mp (asym l hl)
  obtain ⟨h3, h4⟩ := abs_le.mp (asym u (hl.trans hlu))
  constructor <;> linarith

theorem multiples_eq (w : ℕ → ℝ) (l u : ℝ) (hd : Squarefree d) :
    multiples w l u d = g w d *
      ∑ n ∈ shell (l - log d) (u - log d) with d.Coprime n, g w n := by
  have dp : 0 < (d : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hd.ne_zero
  have iff (n : ℕ) :
      n ∈ (shell (l - log d) (u - log d)).filter (fun n => d.Coprime n) ↔
      d*n ∈ (shell l u).filter (fun k => d ∣ k) := by
    rw [mem_filter, mem_shell, mem_filter, mem_shell, Nat.squarefree_mul_iff,
      exp_sub, exp_sub, exp_log dp, div_lt_iff₀ dp, le_div_iff₀ dp, Nat.cast_mul,
      mul_comm (n : ℝ) (d : ℝ)]
    simp only [hd, dvd_mul_right, and_true, true_and]
    tauto
  rw [multiples, mul_sum]
  symm
  refine sum_bij (fun n _ => d*n) (fun n hn => (iff n).mp hn) ?_ ?_ ?_
  · exact fun _ _ _ _ eq => Nat.mul_left_cancel (Nat.pos_of_ne_zero hd.ne_zero) eq
  · intro k hk
    obtain ⟨n, rfl⟩ := (mem_filter.mp hk).2
    exact ⟨n, (iff n).mpr hk, rfl⟩
  · intro n hn
    obtain ⟨hmem, cop⟩ := mem_filter.mp hn
    exact (g_mul w hd.ne_zero (mem_shell.mp hmem).2.2.ne_zero cop).symm

theorem multiples_upper (hw : ∀ p, 0 ≤ w p)
    (asym : ∀ t : ℝ, 1 ≤ t → |sqSum w (exp t) - a*t| ≤ D)
    (hlu : l ≤ u) (hd : Squarefree d) (fit : 1 + log d ≤ l) :
    multiples w l u d ≤ g w d * (a*(u-l) + 2*D) := by
  rw [multiples_eq w l u hd]
  apply mul_le_mul_of_nonneg_left _ (g_nonneg hw d)
  refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun n _ _ => g_nonneg hw n)).trans ?_
  have h := (abs_le.mp (mass_error asym (show 1 ≤ l - log d by linarith)
    (show l - log d ≤ u - log d by linarith))).2
  unfold mass at h
  linarith only [h]

theorem coprime_loss (hw : ∀ p, 0 ≤ w p) (l u : ℝ)
    (hp : p.Prime) (hq : q.Prime) (hd : d ∣ p*q) :
    mass w l u ≤ (∑ n ∈ shell l u with d.Coprime n, g w n) +
      multiples w l u p + multiples w l u q := by
  unfold mass multiples
  rw [sum_filter, sum_filter, sum_filter, ← sum_add_distrib, ← sum_add_distrib]
  apply sum_le_sum
  intro n _
  have key : ¬p ∣ n → ¬q ∣ n → d.Coprime n := fun h1 h2 =>
    (Nat.coprime_mul_iff_left.mpr
      ⟨hp.coprime_iff_not_dvd.mpr h1, hq.coprime_iff_not_dvd.mpr h2⟩).of_dvd_left hd
  have := g_nonneg hw n
  split_ifs <;> first | linarith | tauto

/-- Dividing by one or two marks costs at most two extra prime-multiple sums. -/
theorem multiples_error (hw : ∀ p, 0 ≤ w p)
    (asym : ∀ t : ℝ, 1 ≤ t → |sqSum w (exp t) - a*t| ≤ D)
    (hlu : l ≤ u) (hp : p.Prime) (hq : q.Prime) (hd : Squarefree d) (div : d ∣ p*q)
    (fit : 1 + log d + max (log p) (log q) ≤ l) :
    |multiples w l u d - g w d * (a*(u-l))| ≤
      g w d * (2*D + (w p + w q) * (a*(u-l) + 2*D)) := by
  have lp := log_nonneg (by exact_mod_cast hp.one_le : (1 : ℝ) ≤ p)
  have fp := le_max_left (log p) (log q)
  have fq := le_max_right (log p) (log q)
  have fit' : 1 ≤ l - log d := by linarith
  have ord : l - log d ≤ u - log d := by linarith
  have hmass := mass_error asym fit' ord
  rw [sub_sub_sub_cancel_right] at hmass
  have h1 := multiples_upper hw asym ord hp.squarefree (by linarith)
  have h2 := multiples_upper hw asym ord hq.squarefree (by linarith)
  rw [g_prime w hp, sub_sub_sub_cancel_right] at h1
  rw [g_prime w hq, sub_sub_sub_cancel_right] at h2
  have extra := coprime_loss hw (l - log d) (u - log d) hp hq div
  have trivial : (∑ n ∈ shell (l - log d) (u - log d) with d.Coprime n, g w n) ≤
      mass w (l - log d) (u - log d) :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun n _ _ => g_nonneg hw n)
  have pos : 0 ≤ multiples w (l-log d) (u-log d) p := sum_nonneg fun n _ => g_nonneg hw n
  have pos' : 0 ≤ multiples w (l-log d) (u-log d) q := sum_nonneg fun n _ => g_nonneg hw n
  rw [multiples_eq w l u hd, ← mul_sub, abs_mul, abs_of_nonneg (g_nonneg hw d)]
  apply mul_le_mul_of_nonneg_left _ (g_nonneg hw d)
  rw [abs_le]
  constructor <;> linarith only [extra, trivial, pos, pos', h1, h2,
    (abs_le.mp hmass).1, (abs_le.mp hmass).2]

end
end RootSieve.Marked
