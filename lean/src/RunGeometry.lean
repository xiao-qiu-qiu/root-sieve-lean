import RunTree

namespace RootSieve.Signed.Window
open Real Polynomial Node

structure Scale (level : ℕ → ℝ) (U V : ℝ) : Prop where
  positive : 1 ≤ V
  bounds : ∀ X : ℕ, 2 * U < log X → 16 ≤ level X ∧ V + log 2 ≤ level X ∧ level X ≤ log X / 3

structure Terminal (f : ℤ[X]) (U V : ℝ) (X : ℕ) (t : Window) : Prop where
  full : Full f t.R
  lower : V ≤ log t.X
  upper : log t.X ≤ 2 * U
  reduced : t.r < t.d
  rounding : ∀ Y : ℝ, 0 ≤ Y - X → Y - X ≤ 2 → 0 ≤ Y / t.d - t.X ∧ Y / t.d - t.X ≤ 2
  positive : 0 < t.w
  atom : t.w * ((t.d : ℝ) * log t.X ^ 2) ≤ log X ^ 2

variable {f : ℤ[X]} {level : ℕ → ℝ} {U V : ℝ} {X : ℕ} {R : Table} {t : Window}

theorem Scale.lower (s : Scale level U V) (active : 2 * U < log X)
    {z : Node} (valid : Valid f X (level X) z) (stop : z.stopped) :
    V ≤ log z.restart := by
  obtain ⟨big, lo, _⟩ := s.bounds X active
  exact (le_sub_iff_add_le.mpr lo).trans (valid.restart_shrink big stop).1

theorem Terminal.width (tt : Terminal f U V X t) :
    0 ≤ (X : ℝ) / t.d - t.X ∧ (X : ℝ) / t.d - t.X ≤ 2 :=
  tt.rounding X (by simp) (by simp)

private theorem extend_width {z : Node} (valid : Valid f X (level X) z) (endpt : z.stopped)
    (tt : Terminal f U V z.restart t) (Y : ℝ) (lo : 0 ≤ Y - X) (hi : Y - X ≤ 2) :
    0 ≤ Y / (z.d * t.d : ℕ) - t.X ∧ Y / (z.d * t.d : ℕ) - t.X ≤ 2 := by
  have dx := valid.dpos
  have d2 : (2 : ℝ) ≤ z.d := by
    exact_mod_cast (show 2 ≤ z.d by have := endpt.1; omega)
  have dp : 0 < (z.d : ℝ) := by positivity
  have xp := valid.xpos
  have gap : (z.restart : ℝ) < X / (z.d : ℝ) ∧ (X : ℝ) / z.d ≤ z.restart + 1 := by
    have hc := Nat.ceil_pos.mpr (exp_pos z.h)
    rw [← exp_log (by positivity : 0 < (X : ℝ) / z.d), ← valid.height]
    rw [← Nat.lt_ceil, ← Nat.cast_one (R := ℝ), ← Nat.cast_add, ← Nat.ceil_le]
    unfold restart
    omega
  rw [Nat.cast_mul, ← div_div]
  apply tt.rounding
  · exact sub_nonneg.mpr (gap.1.le.trans (div_le_div_of_nonneg_right (sub_nonneg.mp lo) dp.le))
  · have delta := (div_le_one dp).mpr (hi.trans d2)
    rw [sub_div] at delta
    linarith only [delta, gap.2]

theorem Terminal.extend {z : Node} (tt : Terminal f U V z.restart t)
    (s : Scale level U V) (active : 2 * U < log X) (valid : Valid f X (level X) z)
    (endpt : z.stopped) : Terminal f U V X (Window.extend X z t) := by
  have hp := valid.hpos
  have xp := hp.trans_le valid.height_le
  have dp := valid.dpos
  have mp : 0 < mass X z := by unfold mass; positivity
  refine ⟨tt.full, tt.lower, tt.upper, ?_, extend_width valid endpt tt, mul_pos mp tt.positive, ?_⟩
  · change z.r + z.d * t.r < z.d * t.d
    have h := Nat.mul_le_mul_left z.d (show t.r + 1 ≤ t.d from tt.reduced)
    rw [Nat.mul_succ] at h
    have := valid.reduced
    omega
  · have lo := s.positive.trans (s.lower active valid endpt)
    have up := (valid.restart_bounds (s.bounds X active).1).2.1
    have h := tt.atom.trans (pow_le_pow_left₀ (zero_le_one.trans lo) up 2)
    change mass X z * t.w * ((↑(z.d * t.d) : ℝ) * log t.X ^ 2) ≤ _
    rw [Nat.cast_mul, show mass X z * t.w * ((z.d : ℝ) * t.d * log t.X ^ 2) =
      (mass X z * z.d) * (t.w * (t.d * log t.X ^ 2)) by ring]
    apply (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ mass X z * z.d)).trans_eq
    unfold mass
    field_simp

theorem terminal (s : Scale level U V) (full : Full f R) (vx : V ≤ log X)
    (mem : t ∈ run level U X R) : Terminal f U V X t := by
  induction X using Nat.strong_induction_on generalizing R t with
  | ind X ih =>
    by_cases active : 2 * U < log X
    · obtain ⟨big, _, fits⟩ := s.bounds X active
      rw [step full big fits active] at mem
      obtain ⟨z, hz, rem⟩ := List.mem_flatMap.mp mem
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp rem
      obtain ⟨vz, endpt⟩ := (valid_root full (by linarith : 0 < level X) fits).leaf hz
      have tt := ih _ (vz.restart_shrink big endpt).2.2 vz.full (s.lower active vz endpt) hu
      exact tt.extend s active vz endpt
    · rw [stop (le_of_not_gt active), List.mem_singleton] at mem
      subst t
      refine ⟨full, vx, le_of_not_gt active, by simp [start], ?_, by simp [start], ?_⟩
      · intro Y lo hi
        simpa [start] using And.intro lo hi
      · simp [start]

theorem Terminal.weight_bound (tt : Terminal f U V X t) (hv : 1 ≤ V) :
    t.w ≤ log X ^ 2 / t.d := by
  have dp : 0 < t.d := (Nat.zero_le _).trans_lt tt.reduced
  rw [le_div_iff₀ (by positivity)]
  exact le_trans (mul_le_mul_of_nonneg_left
    (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ (hv.trans tt.lower))) tt.positive.le)
    tt.atom

end RootSieve.Signed.Window
