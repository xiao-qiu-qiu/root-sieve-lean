import RealFrame
import TransferError
import Mathlib.Analysis.SpecialFunctions.Log.Monotone

namespace RootSieve.Signed
open Real Filter Polynomial Finset AnalyticNumberTheory.SieveMethods

def CubeGain (f : ℤ[X]) (a : ℝ) : Prop :=
  ∃ B : ℝ, 0 < B ∧ ∀ᶠ m : ℕ in atTop, ∀ R : Table, Full f R →
    B * log (log m) ^ 2 ≤ defect profile a true R m (log m) (log m / 3)

private theorem flat_model {h v : ℝ} (lo : 1 ≤ h / v) (hi : h / v ≤ 3) :
    model profile true h v = 2 * h := by
  have init := linearSieveUpper_eq_of_le_three
    (show max 1 (h / v) ∈ Set.Icc (1 : ℝ) 3 from
      ⟨le_max_left .., max_le (by norm_num) hi⟩)
  change h * (h / v * (exp (-eulerMascheroniConstant) * linearSieveUpper (max 1 (h / v)))) = _
  rw [init, max_eq_right lo, ← mul_div_assoc, exp_neg]
  have hn : h ≠ 0 := by rintro rfl; norm_num at lo
  have vn : v ≠ 0 := by rintro rfl; norm_num at lo
  field_simp

private theorem restart_count {m n : ℕ} {u v : ℝ} (R : Table) (hm : m ≤ n + 1) (hu : u ≤ v) :
    count R m v ≤ count R n u + 1 := by
  classical
  have sub : sift R m ⌈exp v⌉₊ ⊆ insert n (sift R n ⌈exp u⌉₊) := by
    intro i hi
    obtain ⟨hir, free⟩ := mem_filter.mp hi
    have him := mem_range.mp hir
    by_cases he : i = n
    · exact mem_insert.mpr (Or.inl he)
    refine mem_insert.mpr (Or.inr (mem_filter.mpr ⟨mem_range.mpr (by omega), ?_⟩))
    exact fun p hp lt => free p hp (lt.trans_le (Nat.ceil_mono (exp_le_exp.mpr hu)))
  exact (card_le_card sub).trans (card_insert_le ..)

private theorem restart_size {h : ℝ} (hh : 2 ≤ h) :
    let n := ⌈exp h⌉₊ - 1
    h ≤ (n : ℝ) ∧ (n : ℝ) ≤ exp h ∧ h / 2 ≤ log n := by
  intro n
  have step : (n : ℝ) + 1 = ⌈exp h⌉₊ := by
    have pos := Nat.ceil_pos.mpr (exp_pos h)
    exact_mod_cast Nat.sub_add_cancel (show 1 ≤ ⌈exp h⌉₊ from pos)
  have lo : exp h ≤ (n : ℝ) + 1 := step.symm ▸ Nat.le_ceil _
  have lower : h ≤ (n : ℝ) := by linarith only [lo, add_one_le_exp h]
  refine ⟨lower, by linarith only [step, Nat.ceil_lt_add_one (exp_pos h).le], ?_⟩
  rw [le_log_iff_exp_le (by linarith only [lower, hh])]
  have half : 2 ≤ exp (h / 2) := by linarith only [hh, add_one_le_exp (h / 2)]
  rw [show exp h = exp (h / 2) * exp (h / 2) by rw [← exp_add]; ring_nf] at lo
  nlinarith only [lo, half]

/-- Restart at the cube-root cutoff after discarding at most one integer. -/
theorem cube_restart {a : ℝ} (ha : 0 < a) : ∀ᶠ h : ℝ in atTop,
    ∀ (R : Table) (m : ℕ) (v : ℝ), RealFrame m h → 1 ≤ h / v → h / v ≤ 3 →
    let n := ⌈exp h⌉₊ - 1
    defect profile a true R n (log n) (log n / 3) ≤
      defect profile a true R m h v + a * cost h := by
  filter_upwards [eventually_ge_atTop (exp 2), eventually_ge_atTop (2 : ℝ)]
    with h hbig hh R m v frame low high
  intro n
  obtain ⟨hn, he, hl⟩ := restart_size hh
  change h ≤ (n : ℝ) at hn
  change (n : ℝ) ≤ exp h at he
  change h / 2 ≤ log n at hl
  have hp : 0 < h := by linarith only [hh]
  have np : 0 < (n : ℝ) := hp.trans_le hn
  have lp : 0 < log n := by linarith only [hh, hl]
  have lh : log n ≤ h := (log_le_iff_le_exp np).mpr he
  have vp : 0 < v := by
    by_contra! bad
    exact (not_lt_of_ge (div_nonpos_of_nonneg_of_nonpos hp.le bad)) (zero_lt_one.trans_le low)
  have uv : log n / 3 ≤ v := by linarith only [lh, (div_le_iff₀ vp).mp high]
  have hm : m ≤ n + 1 := by
    obtain ⟨b, _, hb, hm⟩ := frame
    have hceil := Nat.ceil_mono (show b + exp h ≤ exp h by linarith only [hb])
    unfold n
    omega
  have cnt : (count R m v : ℝ) ≤ count R n (log n / 3) + (1 : ℝ) := by
    exact_mod_cast restart_count R hm uv
  have mono : cost h ≤ cost (log n) := by
    have hmono : log (exp h) / √(exp h) ≤ log n / √(n : ℝ) :=
      log_div_sqrt_antitoneOn (hbig.trans hn) ((hbig.trans hn).trans he) he
    rw [log_exp] at hmono
    have hs := pow_le_pow_left₀ (by positivity) hmono 2
    rw [div_pow, div_pow, sq_sqrt (exp_pos _).le, sq_sqrt np.le] at hs
    rwa [cost, cost, exp_log np]
  have three : log n / (log n / 3) = 3 := by field_simp
  have cm : 0 ≤ a * cost h := by unfold cost; positivity
  have mc := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left mono ha.le)
    (Nat.cast_nonneg (α := ℝ) (count R n (log n / 3)))
  simp only [defect, sign, ite_true, one_mul, flat_model low high,
    flat_model (by rw [three]; norm_num : 1 ≤ log n / (log n / 3)) three.le]
  linarith only [lh, mc, mul_le_mul_of_nonneg_left cnt cm]

theorem cube_child_gain {f : ℤ[X]} {a : ℝ} (ha : 0 < a) (gain : CubeGain f a) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ h : ℝ in atTop, ∀ (R : Table) (m : ℕ) (t v : ℝ),
      Full f R → RealFrame m t → h / 2 ≤ t → 1 ≤ t / v → t / v ≤ 3 →
      B * log h ^ 2 ≤ defect profile a true R m t v := by
  obtain ⟨B, hb, hB⟩ := gain
  obtain ⟨N, hN⟩ := eventually_atTop.mp hB
  obtain ⟨T, hT⟩ := eventually_atTop.mp ((cube_restart ha).and
    ((isLittleO_pow_exp_atTop (n := 2)).bound one_pos))
  refine ⟨B / 8, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (2 * (N : ℝ)), eventually_ge_atTop (2 * T),
    eventually_ge_atTop (16 : ℝ), tendsto_log_atTop.eventually (eventually_ge_atTop (8 * a / B + 1))]
    with h hn hlarge h16 hl R m t v full frame ht lo hi
  let n := ⌈exp t⌉₊ - 1
  obtain ⟨tn, _, lower⟩ := restart_size (show 2 ≤ t by linarith only [h16, ht])
  change t ≤ (n : ℝ) at tn
  change t / 2 ≤ log n at lower
  have big : N ≤ n := Nat.cast_le.mp (by linarith only [hn, ht, tn] : (N : ℝ) ≤ n)
  obtain ⟨restart, tiny⟩ := hT t (by linarith only [ht, hlarge])
  simp only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg t), abs_of_pos (exp_pos t), one_mul] at tiny
  have costle : cost t ≤ 1 := (div_le_one (exp_pos t)).mpr tiny
  have hpos : 0 < h := by linarith only [h16]
  have logbig : log h / 2 ≤ log (log n) := by
    have lh : log (h / 4) ≤ log (log n) :=
      log_le_log (by positivity) (by linarith only [lower, ht])
    have l16 := log_le_log (by norm_num : (0 : ℝ) < 4 ^ 2) (by norm_num; exact h16 : (4 : ℝ)^2 ≤ h)
    rw [log_pow, Nat.cast_ofNat] at l16
    rw [log_div hpos.ne' (by norm_num)] at lh
    linarith only [lh, l16]
  have lg : 1 ≤ log h := by linarith only [hl, show 0 < 8 * a / B by positivity]
  have err : 8 * a ≤ B * log h ^ 2 := by
    have lb : 8 * a / B ≤ log h ^ 2 := by nlinarith only [hl, lg]
    linarith only [(div_le_iff₀ hb).mp lb]
  have child := (hN n big R full).trans (restart R m v frame lo hi)
  have compare := mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (by linarith only [lg] : 0 ≤ log h / 2) logbig 2) hb.le
  linarith only [child, compare, err, mul_le_mul_of_nonneg_left costle ha.le]

end RootSieve.Signed
