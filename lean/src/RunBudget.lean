import RunScale
import RunGeometry

noncomputable section
namespace RootSieve.Signed.Window
open Real Polynomial Filter Jacobsthal.Return.Schedule

structure Control (f : ℤ[X]) (a K C c U : ℝ) : Prop where
  cp : 0 < c
  small : c ≤ 1 / 10
  Cpos : 0 < C
  up : 0 < U
  scale : Scale (cut c U) U (c*U/2)
  one : ∀ X : ℕ, c*U/2 ≤ log X → ∀ R : Table, Full f R → 1 ≤ energy a K R X
  estimates : ∀ X : ℕ, 2*U < log X → ∀ R : Table, Full f R →
    Node.Estimates a K C (cut c U X) X R
  tiny : ∀ X : ℕ, 2*U < log X → Jacobsthal.Return.Schedule.loss C c (log X/U) ≤ 1/2
  cost : ∀ X : ℕ, 2*U < log X → C * (cut c U X / log X) ^ (1.04 : ℝ) =
    Jacobsthal.Return.Schedule.loss C c (log X/U)

theorem controls {f : ℤ[X]} (hf : NoFixedPrime f)
    (q1 : BandQ1 (fun p => (rootsAt f p).card)) {a D : ℝ} (ha : 0 < a)
    (asym : ∀ t : ℝ, 1 ≤ t → |sqSum (ratio f) (exp t) - a * t| ≤ D) :
    ∃ K C c : ℝ, 0 < K ∧ 0 < C ∧ 0 < c ∧ c ≤ 1/10 ∧
      ∀ᶠ U : ℝ in atTop, Control f a K C c U := by
  obtain ⟨K, C, hk, hc, pos, q8⟩ := Node.first_return hf q1 ha asym
  obtain ⟨c, cp, small, ready⟩ := schedule hc pos q8
  refine ⟨K, C, c, hk, hc, cp, small, ?_⟩
  filter_upwards [ready, eventually_gt_atTop (0 : ℝ)] with U h up
  have fit (X : ℕ) (act : 2 * U < log X) : c*U/2 ≤ log X := by
    linarith only [mul_le_mul_of_nonneg_right small up.le, act, up]
  have data (X : ℕ) (act : 2 * U < log X) :=
    (h.2 X (fit X act) (rootsAt f) (fun _ _ => rfl)).2 act
  refine ⟨cp, small, hc, up, ⟨h.1, ?_⟩, fun X vx R full => (h.2 X vx R full).1,
    fun X act R full => ((h.2 X (fit X act) R full).2 act).2.2.2.1,
    fun X act => (data X act).2.2.2.2.1, fun X act => (data X act).2.2.2.2.2⟩
  intro X act
  obtain ⟨big, bu, fits, _⟩ := data X act
  exact ⟨big, by linarith only [bu, h.1, Real.log_two_lt_d9], fits⟩

def room (C c U : ℝ) (X : ℕ) := Jacobsthal.Return.Schedule.budget C c (log X/U)

namespace Control
variable {f : ℤ[X]} {a K C c U : ℝ} {X : ℕ} {z : Node} (ctrl : Control f a K C c U)
include ctrl

theorem room_nonneg (X : ℕ) : 0 ≤ room C c U X := by
  exact mul_nonneg (mul_nonneg ctrl.Cpos.le (rpow_nonneg ctrl.cp.le _)) (reserve_nonneg _)

theorem room_le (X : ℕ) : room C c U X ≤ Jacobsthal.Return.Schedule.total C c :=
  budget_le ctrl.Cpos.le ctrl.cp.le _

theorem loss_nonneg (act : 2 * U < log X) : 0 ≤ Jacobsthal.Return.Schedule.loss C c (log X/U) := by
  rw [← ctrl.cost X act]
  have cutpos := (ctrl.scale.bounds X act).1
  have hx : 0 < log X := by linarith [ctrl.up]
  exact mul_nonneg ctrl.Cpos.le (rpow_nonneg (by positivity) _)

theorem drop (act : 2 * U < log X) (vz : Node.Valid f X (cut c U X) z) (stop : z.stopped) :
    room C c U z.restart + Jacobsthal.Return.Schedule.loss C c (log X/U) ≤ room C c U X := by
  have big := (ctrl.scale.bounds X act).1
  have lo := ctrl.scale.positive.trans (ctrl.scale.lower act vz stop)
  have shrink := (vz.restart_shrink big stop).2.1
  have xp := vz.hpos.trans_le vz.height_le
  refine budget_drop ctrl.Cpos.le ctrl.cp.le ((one_le_div ctrl.up).mpr (by linarith [ctrl.up]))
    (div_pos (zero_lt_one.trans_le lo) ctrl.up) ?_
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (by linarith) ctrl.up.le

end Control
end RootSieve.Signed.Window
