import SampleModel
import JacobsthalCentered

noncomputable section
namespace RootSieve.Sample
open Real Finset Square Jacobsthal.Lists Jacobsthal.Spectrum
open scoped Classical

variable {h n Q a r Y : ℕ} {draw : Draw h n} {terms : Choice h n → Term} {M : ℝ}

theorem Valid.consistent (v : Valid Q a r draw terms M) : draw.Consistent (entry a r terms) := by
  intro i t u ht hu k
  unfold entry at ht hu
  split at ht
  swap
  · contradiction
  rename_i p1
  split at hu
  swap
  · contradiction
  rename_i p2
  obtain ⟨mem, cop⟩ := v.drawn i ht k
  have eq := congrFun (congrFun (p1.trans p2.symm) (draw.modulus k (i k))) mem
  exact Nat.ModEq.cancel_left_of_coprime cop
    (Nat.ModEq.add_left_cancel' r ((ZMod.natCast_eq_natCast_iff _ _ _).mp eq))

theorem Valid.limited (v : Valid Q a r draw terms M) (i : Choice h n) (t : ℕ) :
    |entry a r terms i t| ≤ M := by
  unfold entry
  split
  · exact v.bound i
  · rw [abs_zero]
    exact (abs_nonneg _).trans (v.bound i)

theorem Valid.moment (v : Valid Q a r draw terms M) (hn : 0 < n) (Y : ℕ) :
    (∑ t ∈ range (length Y a r), Draw.average (entry a r terms) t ^ 2) ≤
      ((length Y a r : ℝ) * draw.rowCost / (n : ℝ) ^ h + 1) * M ^ 2 :=
  draw.energy hn v.consistent v.limited

private theorem pattern_count (Y : ℕ) (s : Finset ℕ) (σ : Colour s)
    (primes : ∀ p ∈ s, Nat.Prime p) :
    |(((range Y).filter fun j => pattern s j = σ).card : ℝ) -
      (Y : ℝ) / (∏ p ∈ s, (p : ℝ))| ≤ 1 := by
  let res (p : ℕ) := if h : p ∈ s then (σ p h).val else 0
  have eq : ((range Y).filter fun j => pattern s j = σ) =
      (range Y).filter fun j => ∀ p ∈ s, j % p = res p % p := by
    apply filter_congr
    intro j _
    rw [funext_iff]
    apply forall_congr'
    intro p
    rw [funext_iff]
    apply forall_congr'
    intro hp
    let : NeZero p := ⟨(primes p hp).ne_zero⟩
    rw [show res p = (σ p hp).val from dite_eq_left hp,
      Nat.mod_eq_of_lt (σ p hp).val_lt, ← ZMod.val_natCast, (ZMod.val_injective p).eq_iff]
    rfl
  rw [eq]
  exact Jacobsthal.Signed.intersection_bound s res Y primes

private theorem transport (v : Valid Q a r draw terms M) (i : Choice h n)
    (nz : (terms i).coeff ≠ 0) (test : ℕ → Prop) [DecidablePred test] :
    (∑ t ∈ (range (length Y a r)).filter (fun t => test (r + a * t)), entry a r terms i t) =
    (((range Y).filter test).filter fun j => pattern (terms i).s j = (terms i).σ).card *
      (terms i).coeff := by
  have ap := (Nat.zero_le _).trans_lt v.reduced
  have len (t : ℕ) : t < length Y a r ↔ r + a * t < Y := by
    rw [length, ← Nat.succ_le_iff, Nat.le_div_iff_mul_le ap, Nat.succ_mul, mul_comm t a]
    omega
  let A := ((range (length Y a r)).filter fun t => test (r + a * t)).filter
    fun t => pattern (terms i).s (r + a * t) = (terms i).σ
  let B := ((range Y).filter test).filter fun j => pattern (terms i).s j = (terms i).σ
  have recover (j : ℕ) (hj : j ∈ B) : r + a * (j / a) = j := by
    have eq := v.core i nz j (mem_filter.mp hj).2
    rw [← eq, Nat.mod_add_div]
  have card : A.card = B.card := by
    refine card_bij' (fun t _ => r + a * t) (fun j _ => j / a) ?_ ?_ ?_ recover
    · intro t ht
      simpa only [A, B, mem_filter, mem_range, len] using ht
    · intro j hj
      simp only [A, mem_filter, mem_range, len, recover j hj]
      simpa only [B, mem_filter, mem_range] using hj
    · intro t _
      rw [Nat.add_mul_div_left _ _ ap, Nat.div_eq_of_lt v.reduced, zero_add]
  unfold entry
  rw [← sum_filter, sum_const, nsmul_eq_mul, card]

theorem Valid.center_row (v : Valid Q a r draw terms M) (Y : ℕ) (i : Choice h n)
    {q c : ℕ} (hp : q.Prime) (hc : c < q) :
    (terms i).coeff * discrepancy Y q (c : ZMod q) (terms i).s (terms i).σ -
      centered (range (length Y a r)) (along r a q) (entry a r terms i) q c ≤ M / q := by
  have qp : 0 < (q : ℝ) := by exact_mod_cast hp.pos
  have mp := (abs_nonneg _).trans (v.bound i)
  by_cases nz : (terms i).coeff = 0
  · simpa [nz, centered, classSum, entry] using div_nonneg mp qp.le
  have all := transport (Y := Y) v i nz (fun _ => True)
  simp only [filter_true] at all
  have cls := transport (Y := Y) v i nz (fun j : ℕ => (j : ZMod q) = c)
  simp only [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hc] at cls
  have err := pattern_count Y _ (terms i).σ (v.primes i nz)
  let d := (((range Y).filter fun j => pattern (terms i).s j = (terms i).σ).card : ℝ) -
    (Y : ℝ) / (∏ p ∈ (terms i).s, (p : ℝ))
  have e : (terms i).coeff * d ≤ M := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) err).trans (v.bound i)
  unfold discrepancy slot centered classSum along
  simp only [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hc]
  rw [cls, all]
  refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right e qp.le)
  unfold d
  ring

def center (Y a r : ℕ) (terms : Choice h n → Term) (q : ℕ) :=
  centered (range (length Y a r)) (along r a q) (Draw.average (entry a r terms)) q

theorem Valid.replace (v : Valid Q a r draw terms M) (hn : 0 < n) (Y : ℕ)
    {q c : ℕ} (hp : q.Prime) (hc : c < q) :
    score Y terms q c - center Y a r terms q c ≤ M / q := by
  have card : (Fintype.card (Choice h n) : ℝ) = (n : ℝ) ^ h := by simp [Choice]
  rw [score, center, Jacobsthal.Cartesian.centered_average, ← div_eq_inv_mul,
    ← sub_div, ← sum_sub_distrib, div_le_iff₀ (by positivity), mul_comm, ← card, ← card_univ,
    ← nsmul_eq_mul, ← sum_const]
  exact sum_le_sum fun i _ => v.center_row Y i hp hc

end RootSieve.Sample
