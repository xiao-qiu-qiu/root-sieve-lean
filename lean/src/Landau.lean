import LandauClass

noncomputable section
namespace RootSieve.Landau
open Ideal NumberField Filter Finset
open scoped Classical nonZeroDivisors

variable (K : Type*) [Field K] [NumberField K]

def ideals (x : ℝ) : ℝ :=
  Nat.card {I : (Ideal (𝓞 K))⁰ // absNorm (I : Ideal (𝓞 K)) ≤ x}

theorem eventual :
    ∃ k C : ℝ, 0 < k ∧ 0 < C ∧ ∀ᶠ x : ℝ in atTop,
      |ideals K x - k*x| ≤ C*x^(1-delta K) := by
  choose k C kp cp estimate using class_bound K
  refine ⟨∑ c, k c, ∑ c, C c, sum_pos (fun c _ => kp c) univ_nonempty,
    sum_pos (fun c _ => cp c) univ_nonempty, ?_⟩
  filter_upwards [eventually_ge_atTop (0 : ℝ), eventually_all.mpr estimate] with x xp all
  rw [ideals, sum_classes K xp, sum_mul, sum_mul, ← sum_sub_distrib]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun c _ => all c)

theorem ideals_mono {x y : ℝ} (yp : 0 ≤ y) (xy : x ≤ y) : ideals K x ≤ ideals K y := by
  have : Finite {I : (Ideal (𝓞 K))⁰ // absNorm (I : Ideal (𝓞 K)) ≤ y} := by
    simp_rw [← Nat.le_floor_iff yp]
    exact Ring.HasFiniteQuotients.finite_absNorm_le₀ ⌊y⌋₊
  apply Nat.cast_le.mpr
  exact Nat.card_le_card_of_injective (fun I => ⟨I.1, I.2.trans xy⟩)
    fun _ _ h => Subtype.ext (Subtype.mk.inj h)

theorem count_explicit :
    ∃ k C : ℝ, 0 < k ∧ 0 < C ∧ ∀ x : ℝ, 1 ≤ x →
      |ideals K x - k*x| ≤ C*x^(1-delta K) := by
  obtain ⟨k, C, kp, cp, late⟩ := eventual K
  obtain ⟨T, bound⟩ := eventually_atTop.mp (late.and (eventually_ge_atTop (1 : ℝ)))
  have tp : 0 < T := zero_lt_one.trans_le (bound T le_rfl).2
  have finite : 0 ≤ ideals K T := Nat.cast_nonneg _
  refine ⟨k, C + ideals K T + k*T, kp, by positivity, ?_⟩
  intro x hx
  have xp : 0 < x := zero_lt_one.trans_le hx
  rcases le_total T x with tx | xt
  · exact (bound x tx).1.trans (mul_le_mul_of_nonneg_right
      (by linarith [mul_pos kp tp]) (by positivity))
  have h : 1 ≤ x^(1-delta K) := Real.one_le_rpow hx (sub_nonneg.mpr (delta_bounds K).2.le)
  refine le_trans ?_ (le_mul_of_one_le_right (by positivity) h)
  rw [abs_le]
  have nonneg : 0 ≤ ideals K x := Nat.cast_nonneg _
  constructor
  · linarith only [nonneg, mul_le_mul_of_nonneg_left xt kp.le, cp, finite]
  · linarith only [ideals_mono K tp.le xt, mul_pos kp xp, mul_pos kp tp, cp]

/-- The number of nonzero integral ideals up to norm `x`, with a power saving.
The explicit choice of exponent is `delta K = 1 / (2 * [K : ℚ])`. -/
theorem count :
    ∃ κ δ C : ℝ, 0 < κ ∧ 0 < δ ∧ δ < 1 ∧ 0 < C ∧ ∀ x : ℝ, 1 ≤ x →
      |(Nat.card {I : (Ideal (𝓞 K))⁰ // Ideal.absNorm (I : Ideal (𝓞 K)) ≤ x} : ℝ) - κ*x| ≤
        C * x^(1-δ) := by
  obtain ⟨κ, C, kp, cp, bound⟩ := count_explicit K
  exact ⟨κ, delta K, C, kp, (delta_bounds K).1, (delta_bounds K).2, cp, bound⟩

end RootSieve.Landau
