import ColourRun
import ColourExtract

namespace RootSieve.Signed.Window
open Real Polynomial Filter Node

theorem colour_test {f : ℤ[X]} (hf : NoFixedPrime f)
    (q1 : BandQ1 (fun p => (rootsAt f p).card)) (dense : DenseChoices f) (C c : ℝ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ X : ℕ in atTop, ∀ (a K U : ℝ) (R : Table) (S : Finset (ℕ × ℤ)),
      Control f a K C c U → Full f R → 2 * U < log X → Candidates (log X) S →
      ρ ≤ sum (run (cut c U) U X R) (missed (log X) S) := by
  obtain ⟨ρ, hp, test⟩ := colour_extract hf q1 dense
    (exp_pos (-2 * Jacobsthal.Return.Schedule.total C c))
  refine ⟨ρ, hp, ?_⟩
  filter_upwards [test] with X bound a K U R S ctrl full act cand
  have xp : 0 < log X := by linarith [ctrl.up]
  have big := (ctrl.scale.bounds X act).1
  have bp : 0 < cut c U X := by linarith
  have t : 1 ≤ 1 + log (log X / U) :=
    le_add_of_nonneg_right (log_nonneg ((one_le_div ctrl.up).mpr (by linarith [ctrl.up])))
  have fits : cut c U X ≤ 0.25 * log X := by
    have h := mul_le_of_le_one_right ctrl.cp.le
      (rpow_le_one_of_one_le_of_nonpos t (by norm_num : (-0.98 : ℝ) ≤ 0))
    exact mul_le_mul_of_nonneg_right (h.trans (ctrl.small.trans (by norm_num))) xp.le
  exact (bound R _ S (continuation c U X S) full bp fits cand (fun _ => le_max_left _ _)
    (ctrl.continuation_lower full act fits S)).trans (ctrl.continuation_sum full act S)

end RootSieve.Signed.Window
