import ColourTest
import CubeReduction

open scoped Classical
noncomputable section
namespace RootSieve.Signed.Window
open Real Polynomial Filter Node

def terminalScale (X : ℕ) : ℝ := log X ^ (0.01 : ℝ)

def residual (a K η : ℝ) (X : ℕ) (S : Finset (ℕ × ℤ)) (t : Window) : ℝ :=
  if value a K t ≤ η * log (log X) ^ 2 then missed (log X) S t else 0

/-- The list assertion needed from the record and interpolation arguments. -/
def Capture (f : ℤ[X]) (a K c : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧ ∀ᶠ X : ℕ in atTop,
    ∀ R : Table, Full f R → ∃ S : Finset (ℕ × ℤ), Candidates (log X) S ∧
      sum (run (cut c (terminalScale X)) (terminalScale X) X R) (residual a K η X S) ≤ ε

theorem terminal_growth : Tendsto terminalScale atTop atTop :=
  (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 0.01)).comp
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

theorem active_eventually : ∀ᶠ X : ℕ in atTop, 2 * terminalScale X < log X := by
  have lg : Tendsto (fun X : ℕ => log X) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have grow := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 0.99)).comp lg
  filter_upwards [lg.eventually_gt_atTop 0, grow.eventually_gt_atTop 2] with X xp hx
  change 2 < log X ^ (0.99 : ℝ) at hx
  apply (mul_lt_mul_of_pos_right hx (by positivity : 0 < log X ^ (0.01 : ℝ))).trans_eq
  rw [← Real.rpow_add xp, show (0.99 : ℝ) + 0.01 = 1 by norm_num, Real.rpow_one]

theorem residual_bound {a K η : ℝ} {X : ℕ} {S : Finset (ℕ × ℤ)} {l : List Window}
    (hw : ∀ t ∈ l, 0 ≤ t.w) (he : ∀ t ∈ l, 0 ≤ value a K t) :
    η * log (log X) ^ 2 * (sum l (missed (log X) S) - sum l (residual a K η X S)) ≤
      sum l (value a K) := by
  let T := η * log (log X) ^ 2
  unfold sum
  induction l with
  | nil => simp
  | cons t ts ih =>
    have rest := ih (fun z hz => hw z (List.mem_cons_of_mem _ hz))
      (fun z hz => he z (List.mem_cons_of_mem _ hz))
    have pos := hw t (by simp)
    have h := he t (by simp)
    have bound : T * (missed (log X) S t - residual a K η X S t) ≤ value a K t := by
      unfold residual
      split
      · simpa using h
      · rename_i large
        rw [sub_zero, missed]
        split
        · simpa using h
        · simpa only [mul_one] using (lt_of_not_ge large).le
    simp only [List.map_cons, List.sum_cons]
    unfold T at bound
    linarith only [rest, mul_le_mul_of_nonneg_left bound pos]

end RootSieve.Signed.Window
