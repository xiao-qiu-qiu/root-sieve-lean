import MarkedMoment

namespace RootSieve.Marked
open Real Finset
noncomputable section

def chosen (w : ℕ → ℝ) (P : Finset ℕ) (l u : ℝ) (h : ℕ) :=
  (((Icc 1 ⌊exp u⌋₊).filter Squarefree) \ bad P l u h).filter (fun n => 0 < g w n)

variable {w : ℕ → ℝ} {P : Finset ℕ} {l u a D : ℝ} {h n : ℕ}

theorem mem_chosen : n ∈ chosen w P l u h ↔
    Squarefree n ∧ (n : ℝ) ≤ exp u ∧ 0 < g w n ∧
      (exp l < n → h ≤ (P.filter (fun p => p ∣ n)).card) := by
  simp only [chosen, bad, mem_filter, mem_sdiff, mem_shell, mem_Icc, Nat.le_floor_iff (exp_pos _).le,
    hits, Nat.cast_lt]
  constructor
  · rintro ⟨⟨⟨⟨_, high⟩, sq⟩, outside⟩, pos⟩
    exact ⟨sq, high, pos, fun low => le_of_not_gt fun few => outside ⟨⟨low, high, sq⟩, few⟩⟩
  · rintro ⟨sq, high, pos, many⟩
    exact ⟨⟨⟨⟨Nat.pos_of_ne_zero sq.ne_zero, high⟩, sq⟩,
      fun hbad => (many hbad.1.1).not_gt hbad.2⟩, pos⟩

theorem chosen_mass (hw : ∀ p, 0 ≤ w p) (P : Finset ℕ) (l u : ℝ) (h : ℕ) :
    (∑ n ∈ chosen w P l u h, g w n) = sqSum w (exp u) - ∑ n ∈ bad P l u h, g w n := by
  have sub : bad P l u h ⊆ (Icc 1 ⌊exp u⌋₊).filter Squarefree := by
    intro n hn
    obtain ⟨_, high, sq⟩ := mem_shell.mp (mem_filter.mp hn).1
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_ne_zero sq.ne_zero, Nat.le_floor high⟩, sq⟩
  change _ = (∑ n ∈ (Icc 1 ⌊exp u⌋₊).filter Squarefree, g w n) - _
  rw [← sum_sdiff_eq_sub sub, chosen, sum_filter]
  apply sum_congr rfl
  intro n _
  split
  · rfl
  · next hle => exact le_antisymm (g_nonneg hw n) (le_of_not_gt hle)

private theorem discard_arithmetic {B T m : ℝ} (pos : 0 ≤ B) (wide : 10000*D ≤ B)
    (many : 1000 ≤ T)
    (bound : m * (T/2)^2 ≤ (B+2*D)*T + (8*D + 4*(1/10000)*(B+2*D))*T^2) :
    m ≤ B/20 := by
  have tp : 0 < T := by linarith
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos (half_pos tp))
  refine bound.trans ?_
  have first := mul_le_mul_of_nonneg_right wide tp.le
  have second := mul_le_mul_of_nonneg_right wide (sq_nonneg T)
  have third := mul_le_mul_of_nonneg_left many (mul_nonneg pos tp.le)
  linarith only [first, second, third, mul_nonneg pos (sq_nonneg T)]

theorem Setup.discard_small (s : Setup w P a D l u (1/10000)) (ha : 0 < a)
    (wide : 10000*D ≤ a*(u-l)) (many : 1000 ≤ load w P) (gap : (h : ℝ) ≤ load w P / 2) :
    (∑ n ∈ bad P l u h, g w n) ≤ a*(u-l)/20 :=
  discard_arithmetic (mul_nonneg ha.le (sub_nonneg.mpr s.order)) wide many (s.discard h gap)

theorem Setup.choose (s : Setup w P a D l u (1/10000)) (ha : 0 < a)
    (wide : 10000*D ≤ a*(u-l)) (many : 1000 ≤ load w P) (gap : (h : ℝ) ≤ load w P / 2)
    {base gain : ℝ} (upper : u = base + gain/2) (width : u-l ≤ gain) :
    a * (base + 0.4*gain) ≤ ∑ n ∈ chosen w P l u h, g w n ∧
      (∑ n ∈ chosen w P l u h, g w n) ≤ a * (base + gain) := by
  rw [chosen_mass s.nonneg]
  have low := s.discard_small ha wide many gap
  have high : 0 ≤ ∑ n ∈ bad P l u h, g w n := sum_nonneg fun n _ => g_nonneg s.nonneg n
  obtain ⟨h1, h2⟩ := abs_le.mp (s.asym u (s.lower.trans s.order))
  have h3 := mul_le_mul_of_nonneg_left width ha.le
  have h4 := congrArg (a * ·) upper
  have h5 := mul_nonneg ha.le (sub_nonneg.mpr s.order)
  constructor <;> linarith only [low, high, wide, h1, h2, h3, h4, h5]

end
end RootSieve.Marked
