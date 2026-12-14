import PanelEnergy
import JacobsthalPanel

noncomputable section
namespace RootSieve.Signed.Panel
open Real Filter Polynomial Node Finset

def first (X : ℕ) := band (0.27 * log X) (0.28 * log X)
def second (Y : ℕ) := band (0.36 * log Y) (0.365 * log Y)
def length (X p : ℕ) := ⌈(X : ℝ) / p⌉₊ - 1

def error (a : ℝ) (A : Table) (Y q : ℕ) (y : ZMod q) :=
  let W := (Y : ℝ) / q
  max 0 (2 * log W - a * log W ^ 2 / W * count (child A q y) (width Y q y) (log q))

variable {X p q : ℕ}

theorem height (big : 2000 ≤ log X) (hp : p ∈ first X) :
    log (length X p) ≤ log X - log p ∧ log X - log p ≤ log (length X p) + 1 ∧
      0.7 * log X ≤ log (length X p) := by
  have prime := (mem_band.mp hp).1
  have pp : 0 < (p : ℝ) := by exact_mod_cast prime.pos
  have xp : 0 < (X : ℝ) := zero_lt_one.trans ((log_pos_iff (Nat.cast_nonneg X)).mp (by linarith))
  have eq : length X p = (X - 1) / p := by
    have lo : (length X p : ℝ) < (X : ℝ) / p := by
      rw [← Nat.lt_ceil]
      have := Nat.ceil_pos.mpr (div_pos xp pp)
      unfold length
      omega
    have hi : (X : ℝ) / p ≤ (length X p : ℝ) + 1 := by
      rw [← Nat.cast_one (R := ℝ), ← Nat.cast_add, ← Nat.ceil_le]
      unfold length
      omega
    have lt : length X p * p < X := by exact_mod_cast (lt_div_iff₀ pp).mp lo
    have le : X ≤ (length X p + 1) * p := by exact_mod_cast (div_le_iff₀ pp).mp hi
    apply le_antisymm
    · rw [Nat.le_div_iff_mul_le prime.pos]; omega
    · rw [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul prime.pos, Nat.succ_eq_add_one]; omega
  rw [eq]
  exact Jacobsthal.Signed.Boundary.panel_height big hp

theorem placement (big : 2000 ≤ log X) (hp : p ∈ first X) (hq : q ∈ second (length X p)) :
    q ∈ band (0.24 * log X) (log p) ∧ (log X - log p) / 4 ≤ log q := by
  obtain ⟨lo, _, wide⟩ := height big hp
  obtain ⟨_, plo, phi⟩ := mem_band.mp hp
  obtain ⟨prime, qlo, qhi⟩ := mem_band.mp hq
  exact ⟨mem_band.mpr ⟨prime, by linarith, by linarith⟩, by linarith⟩

private theorem truncated (R : Table) (hp : p.Prime) (hq : q.Prime)
    (x : ZMod p) (y : ZMod q) :
    count (child (child R p x) q y) (width (width X p x) q y) (log q) ≤
      count (child (child R p x) q y) (width (length X p) q y) (log q) + 1 := by
  classical
  let : NeZero q := ⟨hq.ne_zero⟩
  have near : width X p x ≤ length X p + 1 := by
    have pp : 0 < (p : ℝ) := by exact_mod_cast hp.pos
    have h : X ≤ ⌈(X : ℝ) / p⌉₊ * p := by
      exact_mod_cast (div_le_iff₀ pp).mp (Nat.le_ceil ((X : ℝ) / p))
    unfold width length
    rw [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul hp.pos, Nat.succ_mul, Nat.succ_mul]
    have := hp.pos
    by_cases hz : ⌈(X : ℝ) / p⌉₊ = 0
    · rw [hz, zero_mul] at h
      omega
    have eq : (⌈(X : ℝ) / p⌉₊ - 1) * p + p = ⌈(X : ℝ) / p⌉₊ * p := by
      rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
    omega
  let n := width (length X p) q y
  have small : width (width X p x) q y ≤ n + 1 := by
    have h := (Nat.div_lt_iff_lt_mul hq.pos).mp (Nat.lt_succ_self n)
    rw [Nat.succ_eq_add_one] at h
    rw [width]
    rw [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul hq.pos, Nat.succ_mul]
    have := hq.pos
    omega
  let T := child (child R p x) q y
  have sub : sift T (width (width X p x) q y) ⌈exp (log q)⌉₊ ⊆
      insert n (sift T n ⌈exp (log q)⌉₊) := by
    intro i hi
    obtain ⟨hir, free⟩ := mem_filter.mp hi
    have := mem_range.mp hir
    by_cases he : i = n
    · exact mem_insert.mpr (Or.inl he)
    exact mem_insert.mpr (Or.inr (mem_filter.mpr ⟨mem_range.mpr (by omega), free⟩))
  exact (card_le_card sub).trans (card_insert_le ..)

theorem error_le {a : ℝ} (ha : 0 < a) (R : Table) (big : 2000 ≤ log X)
    (hp : p ∈ first X) (hq : q ∈ second (length X p)) (x : ZMod p) (y : ZMod q) :
    error a (child R p x) (length X p) q y ≤ pay a (two R X p q x y) := by
  let Y := length X p
  let t := log X - log p - log q
  let W := (Y : ℝ) / q
  let T := child (child R p x) q y
  obtain ⟨lo, hi, wide⟩ := height big hp
  obtain ⟨prime, qlo, qhi⟩ := mem_band.mp hq
  have qp : 0 < (q : ℝ) := by exact_mod_cast prime.pos
  have yp : 0 < (Y : ℝ) :=
    zero_lt_one.trans ((log_pos_iff (Nat.cast_nonneg Y)).mp (by unfold Y; linarith))
  have wp : 0 < W := div_pos yp qp
  have logw : log W = log Y - log q := log_div yp.ne' qp.ne'
  have large : 2 ≤ log W := by unfold Y at logw; linarith
  have order : log W ≤ t := by unfold Y at logw; unfold t; linarith
  have top : 0 < log q := by linarith
  have ratios : t / log q ≤ 3 := (div_le_iff₀ top).mpr (by unfold t; linarith)
  have ratlo : 1 ≤ t / log q := (one_le_div top).mpr (by unfold t; linarith)
  have flat : profile true (t / log q) = 2 := by
    have val := Jacobsthal.Signed.Boundary.Linear.flat _ ratios
    rw [Jacobsthal.Signed.Boundary.Linear.profile, max_eq_right ratlo] at val
    exact val
  have cmono : cost t ≤ log W ^ 2 / W := by
    have h := Jacobsthal.Signed.pointCost_antitone large order
    rw [Jacobsthal.Signed.pointCost, Jacobsthal.Signed.pointCost, exp_log wp] at h
    exact h
  have csmall : cost t ≤ 4 := by
    refine (Jacobsthal.Signed.pointCost_antitone le_rfl (large.trans order)).trans ?_
    rw [Jacobsthal.Signed.pointCost, div_le_iff₀ (exp_pos _)]
    linarith [add_one_le_exp 2]
  have cnt : (count T (width (width X p x) q y) (log q) : ℝ) ≤
      count T (width Y q y) (log q) + (1 : ℝ) := by
    exact_mod_cast truncated R (mem_band.mp hp).1 prime x y
  have cpos : 0 ≤ a * cost t := by unfold cost; positivity
  have loss := mul_le_mul_of_nonneg_left cnt cpos
  have diff := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left cmono ha.le)
    (Nat.cast_nonneg (α := ℝ) (count T (width Y q y) (log q)))
  rw [← mul_div_assoc] at diff
  apply max_le (pay_pos ha _)
  apply le_trans _ (add_le_add_left (le_max_right 0 (score a (two R X p q x y))) (4 * a))
  change 2 * log W - a * log W ^ 2 / W * count T (width Y q y) (log q) ≤
    defect profile a true T (width (width X p x) q y) t (log q) + 4 * a
  simp only [defect, sign, ite_true, one_mul, model, flat]
  linarith only [order, loss, diff, mul_le_mul_of_nonneg_left csmall ha.le]

end RootSieve.Signed.Panel
