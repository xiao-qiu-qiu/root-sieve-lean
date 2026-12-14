import LandauPerturb
import LandauCells

noncomputable section
namespace RootSieve.Landau
open Module NumberField NumberField.mixedEmbedding fundamentalCone MeasureTheory Metric
open scoped Classical Pointwise

variable (K : Type*) [Field K] [NumberField K]

private theorem small_ball {d : ℝ} (dp : 0 < d) (half : d ≤ 1 / 2) (b : ℝ) :
    volume.real (closedBall (0 : mixedSpace K) (d*b)) ≤
      d * volume.real (closedBall (0 : mixedSpace K) b) := by
  rw [measureReal_def, volume.addHaar_closedBall_mul_of_pos _ dp,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), mixedEmbedding.finrank]
  refine mul_le_mul_of_nonneg_right ?_ ENNReal.toReal_nonneg
  exact pow_le_of_le_one dp.le (by linarith) Module.finrank_pos.ne'

private theorem union_bound {x y z : Set (mixedSpace K)} (sub : x ⊆ y ∪ z)
    (fy : volume y ≠ ⊤) (fz : volume z ≠ ⊤) :
    volume.real x ≤ volume.real y + volume.real z :=
  (measureReal_mono sub (measure_union_ne_top fy fz)).trans (measureReal_union_le _ _)

theorem sandwich (R : ℝ) (rp : 0 < R) :
    ∃ C d₀ : ℝ, 0 < C ∧ 0 < d₀ ∧ ∀ d : ℝ, 0 < d → d ≤ d₀ →
    ∀ U : Set (mixedSpace K), volume U ≠ ⊤ →
      (∀ y ∈ U, ∃ x ∈ sector K 0, dist x y ≤ R * d^2) →
      (∀ y : mixedSpace K, (∀ x : mixedSpace K, dist y x ≤ R * d^2 → x ∈ sector K 0) → y ∈ U) →
      |volume.real U - shape K 0| ≤ C * d := by
  obtain ⟨B, L, bp, lp, move⟩ := perturb K R rp
  obtain ⟨H, hp, lip⟩ := shape_lipschitz K
  have lpos : 0 < L := by linarith
  let b := B + R
  let ballVol := volume.real (closedBall (0 : mixedSpace K) b)
  have nonneg : 0 ≤ ballVol := measureReal_nonneg
  refine ⟨H * L + ballVol + 1, (1 / 4) / L, by positivity, by positivity, ?_⟩
  intro d dp small U uf outer inner
  have tiny : L * d ≤ 1 / 4 := by rw [mul_comm]; exact (le_div_iff₀ lpos).mp small
  have half : d ≤ 1 / 2 := by nlinarith
  let Z := closedBall (0 : mixedSpace K) (d*b)
  have zf : volume Z ≠ ⊤ := measure_closedBall_lt_top.ne
  have zbound : volume.real Z ≤ d * ballVol := small_ball K dp half b
  have up : U ⊆ sector K (L*d) ∪ Z := by
    intro y hy
    obtain ⟨x, hx, close⟩ := outer y hy
    rcases move d dp half 0 le_rfl x hx y close with mem | near
    · exact Or.inl (by simpa using mem)
    · apply Or.inr
      rw [mem_closedBall, dist_zero_right]
      have le := dist_triangle y x 0
      rw [dist_zero_right, dist_zero_right, dist_comm] at le
      unfold b
      nlinarith only [near, close, le, mul_le_mul_of_nonneg_left
        (show d^2 ≤ d by nlinarith) rp.le]
  have down : sector K (-(L*d)) ⊆ U ∪ Z := by
    intro y hy
    by_cases h : ‖y‖ ≤ B*d
    · refine Or.inr (mem_closedBall.mpr ?_)
      rw [dist_zero_right]
      unfold b
      nlinarith
    apply Or.inl
    apply inner
    intro x hxy
    simpa using ((move d dp half _ (by exact neg_nonpos.mpr (by positivity)) y hy x hxy).resolve_right h)
  have control (e : ℝ) (h : |e| = L*d) :
      volume (sector K e) ≠ ⊤ ∧ |volume.real (sector K e) - shape K 0| ≤ H * (L*d) := by
    have he : 0 < 1 + e - -e := by linarith [(abs_le.mp h.le).1]
    rw [measureReal_def, sector_volume K e he.le, ENNReal.toReal_ofReal (shape_pos K e he).le]
    exact ⟨ENNReal.ofReal_ne_top, h ▸ lip e (by linarith)⟩
  obtain ⟨fu, hu⟩ := control (L*d) (abs_of_pos (by positivity))
  obtain ⟨_, hl⟩ := control (-(L*d)) (by rw [abs_neg, abs_of_pos (by positivity)])
  rw [abs_le]
  constructor
  · linarith only [(abs_le.mp hl).1, union_bound K down uf zf, zbound, dp]
  · linarith only [(abs_le.mp hu).2, union_bound K up fu zf, zbound, dp]

end RootSieve.Landau
