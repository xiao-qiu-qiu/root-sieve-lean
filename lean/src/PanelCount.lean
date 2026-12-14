import ColourBand
import JacobsthalDyadic

namespace RootSieve.Signed.Panel
open Real Filter Polynomial Finset
open Jacobsthal.Signed.Boundary (block mem_block)

def labelled (A : Table) (Q : ℕ) := (block Q).filter fun q => 1 ≤ (A q).card

theorem labelled_count {f : ℤ[X]} (hf : NoFixedPrime f)
    (q1 : BandQ1 (fun p => (rootsAt f p).card)) :
    ∃ J : ℝ, 0 < J ∧ ∀ᶠ Q : ℕ in atTop, ∀ A : Table, Full f A →
      (Q : ℝ) / (J * log Q) ≤ (labelled A Q).card := by
  obtain ⟨C, _, est⟩ := q1 1
  obtain ⟨T, bound⟩ := eventually_atTop.mp (est.and (tendsto_log_atTop.eventually_ge_atTop (4*C)))
  have grow : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  refine ⟨8 * ((f.natDegree : ℝ) + 1), by positivity, ?_⟩
  filter_upwards [grow.eventually_ge_atTop T, eventually_ge_atTop (2 : ℕ)] with Q ht hq A full
  have q2 : 2 ≤ (Q : ℝ) := by exact_mod_cast hq
  have qp : 0 < (Q : ℝ) := by linarith
  have lp : 0 < log Q := log_pos (by linarith)
  let w (q : ℕ) := ((rootsAt f q).card : ℝ) * log q
  have theta (n : ℕ) (hn : Q ≤ n) :
      |(∑ p ∈ Nat.primesLE n, w p) - n| ≤ (n : ℝ) / 4 := by
    have le : (Q : ℝ) ≤ n := Nat.cast_le.mpr hn
    have ln := lp.trans_le (log_le_log qp le)
    obtain ⟨h, lc⟩ := bound n (ht.trans le)
    rw [Nat.floor_natCast, pow_one] at h
    refine h.trans ?_
    rw [div_le_iff₀ ln]
    linarith only [mul_le_mul_of_nonneg_left lc (Nat.cast_nonneg (α := ℝ) n)]
  have sub : Q.primesLE ⊆ (2 * Q).primesLE := by
    intro p hp
    obtain ⟨le, prime⟩ := Nat.mem_primesLE.mp hp
    exact Nat.mem_primesLE.mpr ⟨by omega, prime⟩
  have eq : block Q = (2 * Q).primesLE \ Q.primesLE := by
    ext q
    simp only [mem_block, Finset.mem_sdiff, Nat.mem_primesLE]
    grind
  have lo : (Q : ℝ) / 4 ≤ ∑ q ∈ block Q, w q := by
    rw [eq, sum_sdiff_eq_sub sub]
    have hi := (abs_le.mp (theta (2 * Q) (by omega))).1
    rw [Nat.cast_mul, Nat.cast_ofNat] at hi
    linarith only [hi, (abs_le.mp (theta Q le_rfl)).2]
  have hi : (∑ q ∈ block Q, w q) ≤
      ∑ _q ∈ labelled A Q, (f.natDegree + 1 : ℝ) * (2 * log Q) := by
    rw [labelled, sum_filter]
    apply sum_le_sum
    intro q hq'
    obtain ⟨_, top, prime⟩ := mem_block.mp hq'
    rw [full q prime]
    unfold w
    split
    · have qpos : 1 ≤ (q : ℝ) := by exact_mod_cast prime.one_le
      have lg := log_le_log (zero_lt_one.trans_le qpos)
        (show (q : ℝ) ≤ 2 * Q by exact_mod_cast top)
      rw [log_mul (by norm_num) qp.ne'] at lg
      exact mul_le_mul ((Nat.cast_le.mpr (local_bounds hf prime).1).trans
        (le_add_of_nonneg_right zero_le_one))
        (by linarith only [lg, log_le_log (by norm_num : (0 : ℝ) < 2) q2])
        (log_nonneg qpos) (by positivity)
    · rename_i empty
      simp [show (rootsAt f q).card = 0 by omega]
  rw [sum_const, nsmul_eq_mul] at hi
  rw [div_le_iff₀ (by positivity)]
  linarith only [lo, hi]

end RootSieve.Signed.Panel
