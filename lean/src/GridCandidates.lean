import GridCentres
import ColourRun
import ColourExtract

open Finset Real
open scoped Classical
noncomputable section
namespace RootSieve.Grid
open Jacobsthal.Denominator Signed Signed.Node Signed.Window

def span (X : ℕ) := expFloor (0.2 * log X)
def entry (a : ℚ) := (a.den, a.num)

variable {X : ℕ} {pool : Finset ℚ}

theorem span_le (X : ℕ) : (span X : ℝ) ≤ exp (0.2 * log X) :=
  Nat.floor_le (exp_pos _).le

private theorem determinant {a b : ℚ} (big : 10 ≤ log X)
    (ha : small X (span X) a) (hb : small X (span X) b) :
    (((a.den : ℤ) * b.num - (b.den : ℤ) * a.num).natAbs : ℝ) ≤ exp (2 * log X) := by
  have xp := zero_lt_one.trans ((log_pos_iff (Nat.cast_nonneg X)).mp (by linarith only [big]))
  have term {u v : ℚ} (hu : small X (span X) u) (hv : small X (span X) v) :
      |(u.den : ℝ) * v.num| ≤ 2 * exp (1.4 * log X) := by
    have n : |(v.num : ℝ)| ≤ 2 * exp (0.2 * log X) * exp (log X) := by
      rw [exp_log xp]
      have h := Nat.cast_le (α := ℝ) |>.mpr hv.2
      rw [Nat.cast_natAbs, Int.cast_abs, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat] at h
      exact h.trans (by gcongr; exact span_le X)
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    refine (mul_le_mul ((Nat.cast_le.mpr hu.1).trans (span_le X)) n (abs_nonneg _)
      (exp_pos _).le).trans_eq ?_
    rw [show 1.4 * log X = 0.2 * log X + (0.2 * log X + log X) by ring, exp_add, exp_add]
    ring
  simp only [Nat.cast_natAbs, Int.cast_abs, Int.cast_sub, Int.cast_mul, Int.cast_natCast]
  refine (abs_sub _ _).trans ((add_le_add (term ha hb) (term hb ha)).trans ?_)
  have four : 4 ≤ exp (0.6 * log X) := by linarith only [big, add_one_le_exp (0.6 * log X)]
  rw [show 2 * log X = 0.6 * log X + 1.4 * log X by ring, exp_add]
  linarith only [mul_le_mul_of_nonneg_right four (exp_pos (1.4 * log X)).le]

theorem candidates (big : 10 ≤ log X) (few : (pool.card : ℝ) ≤ exp (log X / 100))
    (bounded : ∀ a ∈ pool, small X (span X) a) :
    Candidates (log X) (pool.image entry) := by
  refine ⟨(Nat.cast_le.mpr card_image_le).trans few, ?_, ?_⟩
  · intro j hj
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hj
    exact ⟨a.den_pos, (Nat.cast_le.mpr (bounded a ha).1).trans (span_le X)⟩
  intro j hj k hk ne
  obtain ⟨a, ha, rfl⟩ := mem_image.mp hj
  obtain ⟨b, hb, rfl⟩ := mem_image.mp hk
  refine ⟨?_, determinant big (bounded a ha) (bounded b hb)⟩
  intro zero
  apply ne
  apply congrArg entry
  rw [← Rat.num_divInt_den a, ← Rat.num_divInt_den b]
  apply (Rat.divInt_eq_divInt_iff (Int.natCast_ne_zero.mpr a.den_nz)
    (Int.natCast_ne_zero.mpr b.den_nz)).mpr
  rw [mul_comm, mul_comm b.num]
  exact (sub_eq_zero.mp zero).symm

theorem point_covered {t : Window} {a : ℚ} (ha : a ∈ pool)
    (hit : matchesPoint (span X) a (t.d, t.r)) :
    covered (log X) (pool.image entry) t := by
  refine ⟨entry a, mem_image_of_mem _ ha, fun p hp dvd large => ?_⟩
  have gt : span X < p := Nat.cast_lt.mp ((span_le X).trans_lt
    ((lt_log_iff_exp_lt (by exact_mod_cast hp.pos : 0 < (p : ℝ))).mp large))
  have eq := (ZMod.intCast_eq_intCast_iff _ _ _).mpr (hit p hp gt dvd)
  simpa only [agrees, entry, Int.cast_mul, Int.cast_natCast] using eq.symm

end RootSieve.Grid
