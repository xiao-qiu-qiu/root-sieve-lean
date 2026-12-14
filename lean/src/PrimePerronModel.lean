import PrimeTrig

namespace RootSieve.PrimeSeries
open Filter

def PerronInput (a : ℕ → ℝ) : Prop :=
  ∃ F : ℂ → ℂ, (∀ s : ℂ, 1 < s.re → s.re ≤ 2 → LSeries (coeff a) s = F s) ∧
    ∃ d D : ℝ, 0 < d ∧ d ≤ 1/8 ∧ 0 < D ∧
      ∀ᶠ L : ℝ in atTop, ∀ z : ℂ, 1 - d/L ≤ z.re → z.re ≤ 1.5 → |z.im| ≤ Real.exp L →
        DifferentiableAt ℂ F z ∧ ‖F z‖ ≤ D * L^2

end RootSieve.PrimeSeries
