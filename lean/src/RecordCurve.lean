import Record
import LinePull

open Finset Real Filter
open scoped Classical
noncomputable section
namespace RootSieve.Lines
open Signed Signed.Window Jacobsthal.Cartesian Jacobsthal.Denominator
open Jacobsthal.Grid (limitAt)
open Jacobsthal.Signed.Boundary (block mem_block)

def rate (X : ℕ) := exp (gain (log (log X)))

theorem fast_rate (d : ℕ) : ∀ᶠ X : ℕ in atTop,
    1 ≤ log X ∧ 100 ≤ rate X ∧ 100 * log X ≤ rate X ∧
    100 * ((d : ℝ) + 1) * exp (2 * log (log X)) ≤ rate X ∧
    (d : ℝ) + 1 ≤ rate X ^ 4 := by
  have lg : Tendsto (fun X : ℕ => log X) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have ll := tendsto_log_atTop.comp lg
  filter_upwards [lg.eventually_ge_atTop 1, ll.eventually_ge_atTop 30000000,
    ll.eventually_ge_atTop (100 * ((d : ℝ) + 1))] with X h high wide
  let ell := log (log X)
  change 30000000 ≤ ell at high
  change 100 * ((d : ℝ) + 1) ≤ ell at wide
  have ep : 0 < ell := by linarith
  have h1 : 100 * ((d : ℝ) + 1) ≤ exp ell := by linarith only [wide, add_one_le_exp ell]
  have h2 : 100 * ((d : ℝ) + 1) * exp (2 * ell) ≤ rate X := by
    refine (mul_le_mul_of_nonneg_right h1 (exp_pos _).le).trans ?_
    rw [← exp_add, rate, exp_le_exp]
    change ell + 2 * ell ≤ 0.0000001 * ell ^ 2
    nlinarith only [high, mul_le_mul_of_nonneg_right high ep.le]
  have top : 100 * log X ≤ rate X := by
    have lower : log X ≤ exp (2 * ell) :=
      (exp_log (zero_lt_one.trans_le h)).symm.le.trans (exp_le_exp.mpr (show ell ≤ 2 * ell by linarith))
    exact (mul_le_mul (by linarith [Nat.cast_nonneg (α := ℝ) d] :
      (100 : ℝ) ≤ 100 * ((d : ℝ) + 1)) lower (by linarith) (by positivity)).trans h2
  have big : 100 ≤ rate X := by linarith only [h, top]
  refine ⟨h, big, top, h2, ?_⟩
  have le := (le_mul_of_one_le_right (by positivity : 0 ≤ 100 * ((d : ℝ) + 1))
    (one_le_exp_iff.mpr (show 0 ≤ 2 * ell by positivity))).trans h2
  have one : 1 ≤ rate X := by linarith
  exact (show (d : ℝ) + 1 ≤ rate X by linarith [Nat.cast_nonneg (α := ℝ) d]).trans
    (le_self_pow₀ one (by decide))

theorem labelled_eq {f : Polynomial ℤ} {A : Table} (full : Full f A) (Q : ℕ) :
    Panel.labelled A Q = Panel.labelled (rootsAt f) Q := by
  exact filter_congr fun q hq => by rw [full q (mem_block.mp hq).2.2]

namespace Data
variable {X : ℕ} {f : Polynomial ℤ} {choose : ℕ → ℕ → Finset ℕ}
  {u v : Data (log (log X))}

def accepts (f : Polynomial ℤ) (choose : ℕ → ℕ → Finset ℕ) (X : ℕ)
    (u : Data (log (log X))) (R : Table) (d r : ℕ) : Prop :=
  accepted R (Panel.labelled (rootsAt f) u.Q) (u.slopes f choose) (rate X) d r

structure Usable (f : Polynomial ℤ) (choose : ℕ → ℕ → Finset ℕ) (X : ℕ)
    (u : Data (log (log X))) : Prop extends Decodable f choose u where
  encoded : u.stamp ∈ book (log (log X)) (capacity X)
  cap : u.Q ≤ limitAt X
  low : 1 ≤ log u.Q
  high : log (2 * (u.Q : ℝ)) ≤ log X
  large : log (log X) ^ 2 ≤ log u.Q
  many : (u.Q : ℝ) ≤ exp (2 * log (log X)) * (Panel.labelled (rootsAt f) u.Q).card
  sparse : Jacobsthal.Lists.density (Panel.labelled (rootsAt f) u.Q) (u.test f choose)
    (exp (-1.2 * gain (log (log X)))) ≤ exp (-100 * gain (log (log X)))

theorem accepts_eq (hu : Usable f choose X u) (hv : Usable f choose X v)
    (same : u.stamp = v.stamp) : accepts f choose X u = accepts f choose X v := by
  obtain ⟨q, slopes⟩ := reconstruct hu.toDecodable hv.toDecodable same
  funext R d r
  rw [accepts, accepts, q, slopes]

theorem curve_at (hf : NoFixedPrime f)
    (ready : 1 ≤ log X ∧ 100 ≤ rate X ∧ 100 * log X ≤ rate X ∧
      100 * ((f.natDegree : ℝ) + 1) * exp (2 * log (log X)) ≤ rate X ∧
      (f.natDegree : ℝ) + 1 ≤ rate X ^ 4)
    (R : Table) (full : Full f R) (u : Data (log (log X))) (h : Usable f choose X u) :
    ∃ curve : Curve (limitAt X), ∀ d r : ℕ, d ≤ X → r ≤ X →
      accepts f choose X u R d r → curve.through d r := by
  obtain ⟨top, large, fast, many, fits⟩ := ready
  let P := Panel.labelled (rootsAt f) u.Q
  have sub : P ⊆ block u.Q := filter_subset _ _
  have qp := zero_lt_one.trans ((log_pos_iff (Nat.cast_nonneg u.Q)).mp
    (by linarith only [h.low]))
  have room : rate X ^ 4 ≤ u.Q := by
    rw [rate, ← exp_nat_mul, ← le_log_iff_exp_le qp]
    push_cast
    unfold gain
    linarith only [h.large, sq_nonneg (log (log X))]
  refine interpolate (degree := f.natDegree + 1) R (u.slopes f choose) sub ?_
    large top fast h.low h.high ?_ (by simpa only [Nat.cast_add, Nat.cast_one] using fits)
    h.cap ?_ ?_
  · intro q hq
    have pr := (mem_block.mp (sub hq)).2.2
    rw [full q pr]
    exact (local_bounds hf pr).1.trans (Nat.le_succ _)
  · exact room.trans (Nat.cast_le.mpr (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)))
  · push_cast
    calc
      _ = 100 * ((f.natDegree : ℝ) + 1) * u.Q := by ring
      _ ≤ 100 * ((f.natDegree : ℝ) + 1) * (exp (2 * log (log X)) * P.card) :=
        mul_le_mul_of_nonneg_left h.many (by positivity)
      _ ≤ _ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right many (Nat.cast_nonneg _)
  · refine (pulled_size sub u.p u.b (u.test f choose) _).trans ?_
    rw [div_eq_mul_inv, rate, ← exp_nat_mul, ← exp_neg]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    simpa only [Nat.cast_ofNat, neg_mul] using h.sparse

end Data
end RootSieve.Lines
