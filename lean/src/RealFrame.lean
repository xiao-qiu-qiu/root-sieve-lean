import SignedTransfer

namespace RootSieve.Signed
open Real

/-- The integers of `[b, b + exp h)` are precisely `0, …, m - 1`. -/
def RealFrame (m : ℕ) (h : ℝ) : Prop :=
  ∃ b : ℝ, -1 < b ∧ b ≤ 0 ∧ m = ⌈b + exp h⌉₊

theorem RealFrame.child {m p : ℕ} {h : ℝ} (frame : RealFrame m h)
    (hp : p.Prime) (x : ZMod p) : RealFrame (width m p x) (h - log p) := by
  obtain ⟨b, hb, hb0, hm⟩ := frame
  let : NeZero p := ⟨hp.ne_zero⟩
  have pp : 0 < (p : ℝ) := by exact_mod_cast hp.pos
  refine ⟨(b - x.val) / p, ?_, ?_, ?_⟩
  · have hx : (x.val : ℝ) + 1 ≤ p := by exact_mod_cast x.val_lt
    rw [lt_div_iff₀ pp]
    linarith
  · exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hb0.trans (Nat.cast_nonneg _))) pp.le
  · apply eq_of_forall_lt_iff
    intro j
    have hj : j < width m p x ↔ x.val + p * j < m := by
      rw [width, ← Nat.succ_le_iff, Nat.le_div_iff_mul_le hp.pos, Nat.succ_mul, mul_comm j p]
      have := hp.pos
      omega
    rw [hj, hm, Nat.lt_ceil, Nat.lt_ceil, Nat.cast_add, Nat.cast_mul,
      exp_sub, exp_log pp, ← add_div, lt_div_iff₀ pp]
    constructor <;> intro hlt <;> linarith

theorem RealFrame.error {m : ℕ} {h : ℝ} (frame : RealFrame m h) :
    |(m : ℝ) - exp h| ≤ 1 := by
  obtain ⟨b, hb, hb0, rfl⟩ := frame
  refine abs_le.mpr ⟨?_, ?_⟩
  · linarith only [hb, Nat.le_ceil (b + exp h)]
  · have hi : (⌈b + exp h⌉₊ : ℝ) ≤ ⌈exp h⌉₊ :=
      Nat.cast_le.mpr (Nat.ceil_mono (by linarith only [hb0]))
    linarith only [hi, Nat.ceil_lt_add_one (exp_pos h).le]

end RootSieve.Signed
