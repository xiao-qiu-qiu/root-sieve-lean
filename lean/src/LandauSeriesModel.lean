import Mathlib.NumberTheory.LSeries.SumCoeff
import Mathlib.Analysis.MellinTransform

namespace RootSieve.Landau

structure Continuation (w : ℕ → ℝ) (κ δ : ℝ) where
  G : ℂ → ℂ
  summable : ∀ {s : ℂ}, 1 < s.re → LSeriesSummable (fun n => (w n : ℂ)) s
  analytic : AnalyticOnNhd ℂ G {s : ℂ | 1 - δ < s.re}
  one : G 1 = κ
  eq : ∀ {s : ℂ}, 1 < s.re → G s = (s - 1) * LSeries (fun n => (w n : ℂ)) s
  growth : ∃ D : ℝ, 0 < D ∧ ∀ s : ℂ, 1 - δ/2 ≤ s.re → s.re ≤ 3 →
    ‖G s‖ ≤ D * (|s.im| + 3)^2

end RootSieve.Landau
