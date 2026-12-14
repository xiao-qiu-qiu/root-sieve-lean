import GridWindows
import CaptureReduction

open Real Filter Finset
open scoped Classical
namespace RootSieve.Signed.Window
open Jacobsthal.Grid Jacobsthal.Cartesian

/-- Small lists of curves need only contain the terminal points of low energy. -/
def Curves (f : Polynomial ℤ) (a K c : ℝ) : Prop :=
  ∃ η : ℝ, 0 < η ∧ ∀ᶠ X : ℕ in atTop, ∀ R : Table, Full f R →
    ∃ curves : Finset (Curve (limitAt X)), (curves.card : ℝ) ≤ exp (0.001 * log X) ∧
      ∀ t ∈ run (cut c (terminalScale X)) (terminalScale X) X R,
        value a K t ≤ η * log (log X) ^ 2 → ∃ curve ∈ curves, curve.through t.d t.r

theorem capture_of_curves {f : Polynomial ℤ} (hf : NoFixedPrime f) {a K C c : ℝ}
    (cp : 0 < c) (ctrl : ∀ᶠ U : ℝ in atTop, Control f a K C c U)
    (lists : Curves f a K c) : Capture f a K c := by
  intro ε ep
  obtain ⟨η, hp, enough⟩ := lists
  refine ⟨η, hp, ?_⟩
  have lg : Tendsto (fun X : ℕ => log X) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have small := (isLittleO_pow_exp_pos_mul_atTop 2
    (by norm_num : (0 : ℝ) < 0.05)).tendsto_div_nhds_zero
  have error := (small.comp lg).eventually_le_const (show 0 < ε / 102 by positivity)
  have grow : Tendsto (fun X => c * terminalScale X / 2) atTop atTop := by
    simpa only [mul_div_assoc, div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using
      terminal_growth.const_mul_atTop (show 0 < c / 2 by positivity)
  filter_upwards [enough, error, terminal_growth.eventually ctrl, Grid.grid_budget,
    grow.eventually (thin_fibres hf), active_eventually, Grid.small_height,
    lg.eventually_ge_atTop 1000] with X lists tiny control budget thin act height big R full
  obtain ⟨curves, few, hit⟩ := lists R full
  have fit : c * terminalScale X / 2 ≤ log X := by
    linarith only [mul_le_mul_of_nonneg_right control.small control.up.le, act, control.up]
  let l := run (cut c (terminalScale X)) (terminalScale X) X R
  let good := l.toFinset.filter fun t => value a K t ≤ η * log (log X) ^ 2
  have valid (t : Window) (ht : t ∈ l) := terminal control.scale full fit ht
  have geom (t : Window) (ht : t ∈ l) :=
    (valid t ht).fits control.scale.positive big height
  have mem (t : Window) (ht : t ∈ good) : t ∈ l := List.mem_toFinset.mp (mem_filter.mp ht).1
  have width := thin control.scale full fit good
    (fun t ht => ⟨mem t ht, (geom t (mem t ht)).1⟩)
  have bounded (p : Point) (h : p ∈ good.image place) : p.1 ≤ X ∧ p.2 ≤ X := by
    obtain ⟨t, ht, rfl⟩ := mem_image.mp h
    have le := (geom t (mem t ht)).1
    exact ⟨le, (valid t (mem t ht)).reduced.le.trans le⟩
  have allHit (p : Point) (h : p ∈ good.image place) :
      ∃ curve ∈ curves, curve.through p.1 p.2 := by
    obtain ⟨t, ht, rfl⟩ := mem_image.mp h
    exact hit t (mem t ht) (mem_filter.mp ht).2
  obtain ⟨pool, bad, size, bounded', sparse, found⟩ :=
    budget curves _ few width bounded allHit
  refine ⟨pool.image Grid.entry, Grid.candidates (by linarith only [big]) size bounded', ?_⟩
  refine (exceptional_weight (l := l) (run_nodup control.scale full fit) ?_ ?_ ?_ sparse).trans ?_
  · intro t ht
    exact ⟨(valid t ht).positive, ((valid t ht).weight_bound control.scale.positive).trans
      (div_le_div_of_nonneg_left (sq_nonneg _) (exp_pos _) (geom t ht).2)⟩
  · intro t
    unfold residual missed
    split_ifs <;> norm_num
  · intro t ht ne
    by_cases low : value a K t ≤ η * log (log X) ^ 2
    · have present : place t ∈ good.image place := mem_image_of_mem _
        (mem_filter.mpr ⟨List.mem_toFinset.mpr ht, low⟩)
      refine (found _ present).resolve_right ?_
      rintro ⟨z, hz, h⟩
      exact ne (by rw [residual, ite_eq_left low, missed, ite_eq_left
        (Grid.point_covered (t := t) hz h)])
    exact (ne (by rw [residual, ite_eq_right low])).elim
  · rw [mul_comm]
    exact (le_div_iff₀ (by norm_num : (0 : ℝ) < 102)).mp tiny

theorem saving_of_curves {f : Polynomial ℤ} (hf : NoFixedPrime f)
    (q1 : BandQ1 (fun p => (rootsAt f p).card)) (dense : DenseChoices f)
    (lists : ∀ a D K C c : ℝ, 0 < a → 0 < K → 0 < C → 0 < c → c ≤ 1/10 →
      (∀ t : ℝ, 1 ≤ t → |sqSum (ratio f) (exp t) - a * t| ≤ D) →
      (∀ᶠ U : ℝ in atTop, Control f a K C c U) → Curves f a K c) : Saving f := by
  apply saving_of_capture hf q1 dense
  intro a D K C c ha hk hc cp small asym ctrl
  exact capture_of_curves hf cp ctrl (lists a D K C c ha hk hc cp small asym ctrl)

end RootSieve.Signed.Window
