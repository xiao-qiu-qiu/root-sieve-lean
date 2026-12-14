import IdealCountSeries
import IdealSeries

open Finset ArithmeticFunction
namespace RootSieve.PrimeSeries

theorem ordinary : Nonempty (Model vonMangoldt) := by
  have err : ∀ x : ℝ, 1 ≤ x →
      |(∑ _n ∈ Icc 1 ⌊x⌋₊, (1 : ℝ)) - 1*x| ≤ 1*x^(1-(1/2 : ℝ)) := by
    intro x hx
    have lo := Nat.floor_le (zero_le_one.trans hx)
    have hi := Nat.lt_floor_add_one x
    rw [sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel, mul_one, one_mul, one_mul]
    apply le_trans _ (Real.one_le_rpow hx (by norm_num : (0:ℝ) ≤ 1-1/2))
    rw [abs_le]
    constructor <;> linarith
  obtain ⟨cont⟩ := Landau.continuation (w := fun _ => 1) (fun _ => zero_le_one)
    one_pos (by norm_num) (by norm_num) one_pos err
  refine model (D := 1) cont (by norm_num) (by norm_num) one_pos rfl
    (fun _ => vonMangoldt_nonneg) (fun _ => by simp) ?_
  intro n
  simp only [one_mul]
  exact (Nat.sum_divisorsAntidiagonal' (fun _ j => vonMangoldt j)).trans vonMangoldt_sum

variable (K : Type) [Field K] [NumberField K]

theorem ideal_model : Nonempty (Model (psiCoeff K)) := by
  obtain ⟨κ, δ, kp, dp, small, ⟨cont⟩⟩ := ideals_continuation K
  exact model cont dp small kp (by simp [ideals_one K]) (psiCoeff_nonneg K)
    (psiCoeff_le_vonMangoldt K) (ideals_conv_psiCoeff K)

theorem scaled_le (n : ℕ) :
    |(psiCoeff K n - vonMangoldt n) / ((Module.finrank ℚ K : ℝ) + 1)| ≤ vonMangoldt n := by
  have h := vonMangoldt_nonneg (n := n)
  have t := mul_nonneg (Nat.cast_nonneg (α := ℝ) (Module.finrank ℚ K)) h
  rw [abs_div, abs_of_pos (by positivity : 0 < (Module.finrank ℚ K : ℝ) + 1),
    div_le_iff₀ (by positivity), abs_le]
  constructor <;> linarith only [t, h, psiCoeff_nonneg K n, psiCoeff_le_vonMangoldt K n]

end RootSieve.PrimeSeries
