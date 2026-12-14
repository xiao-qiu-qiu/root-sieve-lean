import BoundaryStart

namespace RootSieve.Signed
open Real Polynomial
noncomputable section

structure Node where
  R : Table
  m : ℕ
  d : ℕ
  r : ℕ
  h : ℝ
  v : ℝ
  i : Bool

namespace Node

def root (X : ℕ) (R : Table) : Node := ⟨R, X, 1, 0, log X, log X / 3, true⟩

def next (n : Node) (p : ℕ) (x : ZMod p) : Node :=
  ⟨child n.R p x, width n.m p x, n.d * p, n.r + n.d * x.val, n.h - log p, log p, !n.i⟩

def stopped (n : Node) : Prop := n.d ≠ 1 ∧ n.i = true ∧ n.h ≤ 3 * n.v

def rank (n : Node) := ⌈exp n.v⌉₊

theorem rank_drop {n : Node} {b : ℝ} {p : ℕ} (mem : p ∈ band b n.v) (x : ZMod p) :
    (n.next p x).rank < n.rank := by
  obtain ⟨hp, _, lt⟩ := mem_band.mp mem
  have pos : 0 < (p : ℝ) := by exact_mod_cast hp.pos
  change ⌈exp (log p)⌉₊ < ⌈exp n.v⌉₊
  rw [exp_log pos, Nat.ceil_natCast, Nat.lt_ceil]
  exact (log_lt_iff_lt_exp pos).mp lt

structure Valid (f : ℤ[X]) (X : ℕ) (b : ℝ) (n : Node) : Prop where
  full : Full f n.R
  frame : RealFrame n.m n.h
  bpos : 0 < b
  bv : b ≤ n.v
  vh : n.v ≤ n.h
  margin : ¬n.stopped → (if n.i then 3 else 2 : ℝ) * n.v ≤ n.h
  reduced : n.r < n.d
  height : n.h = log ((X : ℝ) / n.d)
  first : n.d = 1 → n.i = true
  earlier : n.d ≠ 1 → n.h + n.v ≤ log X
  pair : n.d ≠ 1 → n.i = true → n.h + 2 * n.v ≤ log X

variable {f : ℤ[X]} {X : ℕ} {b : ℝ} {n : Node} {R : Table}

theorem valid_root (full : Full f R) (bp : 0 < b) (fits : b ≤ log X / 3) :
    Valid f X b (root X R) := by
  have xp : 0 < (X : ℝ) := by
    by_contra! bad
    have hz := le_antisymm bad (Nat.cast_nonneg X)
    rw [hz, log_zero] at fits
    linarith
  refine ⟨full, ⟨0, by norm_num, le_rfl, ?_⟩, bp, fits, ?_, ?_, Nat.zero_lt_one,
    ?_, fun _ => rfl, ?_, ?_⟩
  · simp [root, exp_log xp]
  · simp only [root]; linarith
  · intro _
    simp only [root, ite_true]
    linarith
  · simp [root]
  · simp [root]
  · simp [root]

theorem Valid.vpos (valid : Valid f X b n) : 0 < n.v := valid.bpos.trans_le valid.bv

theorem Valid.hpos (valid : Valid f X b n) : 0 < n.h := valid.vpos.trans_le valid.vh

theorem Valid.dpos (valid : Valid f X b n) : 0 < n.d :=
  (Nat.zero_le _).trans_lt valid.reduced

theorem Valid.xpos (valid : Valid f X b n) : 0 < (X : ℝ) := by
  by_contra! bad
  have h := valid.hpos
  rw [valid.height, le_antisymm bad (Nat.cast_nonneg X), zero_div, log_zero] at h
  exact lt_irrefl _ h

theorem Valid.height_le (valid : Valid f X b n) : n.h ≤ log X := by
  have hd : 1 ≤ (n.d : ℝ) := by exact_mod_cast valid.dpos
  rw [valid.height]
  exact log_le_log (div_pos valid.xpos (zero_lt_one.trans_le hd)) (div_le_self valid.xpos.le hd)

theorem Valid.shrink (valid : Valid f X b n) (stop : n.stopped) :
    b ≤ n.h ∧ n.h ≤ 3 / 5 * log X :=
  ⟨valid.bv.trans valid.vh, by linarith only [valid.pair stop.1 stop.2.1, stop.2.2]⟩

theorem Valid.live_iff (valid : Valid f X b n) {p : ℕ} (mem : p ∈ band b n.v) (x : ZMod p) :
    ¬(n.next p x).stopped ↔ n.i = true ∨ 3 < (n.h - log p) / log p := by
  obtain ⟨hp, above, _⟩ := mem_band.mp mem
  have moved := hp.one_lt.trans_le (Nat.le_mul_of_pos_left p valid.dpos)
  rw [lt_div_iff₀ (valid.bpos.trans_le above)]
  cases hi : n.i <;> simp [Node.next, stopped, moved.ne', hi, lt_sub_iff_add_lt]

theorem Valid.next (valid : Valid f X b n) (active : ¬n.stopped)
    {p : ℕ} (mem : p ∈ band b n.v) (x : ZMod p) : Valid f X b (n.next p x) := by
  obtain ⟨hp, above, below⟩ := mem_band.mp mem
  let : NeZero p := ⟨hp.ne_zero⟩
  have moved := hp.one_lt.trans_le (Nat.le_mul_of_pos_left p valid.dpos)
  have margin := valid.margin active
  refine ⟨pull_full valid.full _ _, valid.frame.child hp x, valid.bpos, above, ?_, ?_, ?_, ?_,
    fun h => (moved.ne' h).elim, ?_, ?_⟩
  · change log p ≤ n.h - log p
    split at margin <;> linarith [valid.vpos]
  · intro live
    rcases (valid.live_iff mem x).mp live with hi | gt
    · simp only [Node.next, hi, Bool.not_true, Bool.false_eq_true, ite_false]
      rw [ite_eq_left hi] at margin
      linarith only [below, margin]
    · have bound := (lt_div_iff₀ (valid.bpos.trans_le above)).mp gt
      cases hi : n.i <;> simp [Node.next, hi] <;> linarith [valid.bpos]
  · change n.r + n.d * x.val < n.d * p
    have bound := Nat.mul_le_mul_left n.d (show x.val + 1 ≤ p from x.val_lt)
    rw [Nat.mul_succ] at bound
    have := valid.reduced
    omega
  · have xp := valid.xpos
    have dp : 0 < (n.d : ℝ) := by exact_mod_cast valid.dpos
    have pp : 0 < (p : ℝ) := by exact_mod_cast hp.pos
    change n.h - log p = log ((X : ℝ) / (↑(n.d * p) : ℝ))
    rw [valid.height, Nat.cast_mul, ← div_div, log_div (by positivity) pp.ne']
  · intro _
    simp only [Node.next]
    linarith only [valid.height_le]
  · intro _ upper
    have prior : n.d ≠ 1 := by
      intro h
      simp [Node.next, valid.first h] at upper
    simp only [Node.next]
    linarith only [valid.earlier prior, below]

end Node
end
end RootSieve.Signed
