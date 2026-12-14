import Compress
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

namespace RootSieve
open Finset Real Polynomial

def SqrtUpper (f : ℤ[X]) (C : ℝ) : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ T : Table, Full f T →
    ((survivors T 0 n).card : ℝ) ≤ C * n / log n

theorem compressed_lengths {m p Z : ℕ} {L : ℝ} (hp : p.Prime) (hZ : p ≤ Z)
    (hm : 2 ≤ m) (hl : 2 ≤ L) (gap : L/4 ≤ log m - log Z) :
    2 ≤ m / p + 1 ∧ ((m / p + 1 : ℕ) : ℝ) ≤ 2 * m / p ∧
    L/4 ≤ log (m / p + 1 : ℕ) := by
  have pp : 0 < (p : ℝ) := by exact_mod_cast hp.pos
  have mp : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have le := Real.log_le_log pp (Nat.cast_le.mpr hZ)
  have pm : p ≤ m := by
    by_contra! lt
    have := Real.log_le_log mp (Nat.cast_le.mpr lt.le)
    linarith
  have D := Nat.div_mul_le_self m p
  have E := Nat.lt_mul_div_succ m hp.pos
  have base : 1 ≤ m / p := (Nat.le_div_iff_mul_le hp.pos).mpr (by simpa)
  refine ⟨by omega, ?_, ?_⟩
  · apply (le_div_iff₀ pp).mpr
    exact_mod_cast (show (m / p + 1) * p ≤ 2 * m by rw [Nat.add_mul, one_mul]; omega)
  · have less : (m : ℝ) / p ≤ (↑(m / p + 1 : ℕ) : ℝ) := by
      rw [div_le_iff₀ pp, mul_comm]
      exact_mod_cast E.le
    apply le_trans _ (Real.log_le_log (div_pos mp pp) less)
    rw [Real.log_div mp.ne' pp.ne']
    linarith

theorem middle_loss {f : ℤ[X]} {R : Table} {m p Z : ℕ} {L C : ℝ} (a : ℤ)
    (hf : NoFixedPrime f) (full : Full f R) (hc : 0 < C) (upper : SqrtUpper f C)
    (hp : p.Prime) (large : m ≤ p ^ 2) (hZ : p ≤ Z) (hm : 2 ≤ m)
    (hl : 2 ≤ L) (gap : L/4 ≤ log m - log Z) :
    (loss R a m p : ℝ) ≤ (8 * f.natDegree * C * m / L) * (p : ℝ)⁻¹ := by
  obtain ⟨base, length, logs⟩ := compressed_lengths hp hZ hm hl gap
  have pp : 0 < (p : ℝ) := by exact_mod_cast hp.pos
  have lp : 0 < L := by linarith
  have logpos : 0 < log (m / p + 1 : ℕ) := by linarith
  have size : (R p).card ≤ f.natDegree := (full p hp).trans_le (local_bounds hf hp).1
  refine (compress_loss (a := a) full hp hm large (upper _ base)).trans ?_
  calc
    _ ≤ (f.natDegree : ℝ) * (C * (2 * m / p) / (L/4)) := by
      gcongr
    _ = _ := by field_simp; ring

end RootSieve
