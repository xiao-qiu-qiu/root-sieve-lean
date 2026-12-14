import IdealSeriesBound

namespace RootSieve.PrimeSeries
open Complex Filter
open scoped Topology

variable {w b : ℕ → ℝ} {κ δ D : ℝ}

theorem series_logDeriv (cont : Landau.Continuation w κ δ) (one : w 1 = 1)
    (hb : ∀ n, 0 ≤ b n) (bound : ∀ n, b n ≤ D * ArithmeticFunction.vonMangoldt n)
    (conv : ∀ n : ℕ, (∑ d ∈ n.divisorsAntidiagonal, w d.1 * b d.2) = w n * Real.log n)
    {s : ℂ} (hs : 1 < s.re) :
    logDeriv cont.G s = (s - 1)⁻¹ - LSeries (coeff b) s := by
  have eq : cont.G =ᶠ[𝓝 s] fun z => (z - 1) * LSeries (coeff w) z := by
    filter_upwards [continuous_re.continuousAt.eventually (lt_mem_nhds hs)] with z hz
    exact cont.eq hz
  have nz : s - 1 ≠ 0 := sub_ne_zero.mpr (fun h => by simp [h] at hs)
  have zn : LSeries (coeff w) s ≠ 0 := by
    rw [series_exp cont one hb bound conv hs]
    exact exp_ne_zero _
  have deriv := ((hasDerivAt_id' s).sub_const 1).mul (series_deriv cont hb bound conv hs)
  rw [logDeriv, Pi.div_apply, (deriv.congr_of_eventuallyEq eq).deriv, eq.eq_of_nhds]
  field_simp
  ring

/-- From the convolution identity to the analytic model for the logarithmic derivative. -/
theorem model (cont : Landau.Continuation w κ δ) (hδ : 0 < δ) (small : δ ≤ 1)
    (hk : 0 < κ) (one : w 1 = 1) (hb : ∀ n, 0 ≤ b n)
    (bound : ∀ n, b n ≤ D * ArithmeticFunction.vonMangoldt n)
    (conv : ∀ n : ℕ, (∑ d ∈ n.divisorsAntidiagonal, w d.1 * b d.2) = w n * Real.log n) :
    Nonempty (Model b) := by
  refine ⟨⟨cont.G,δ,hδ,small,cont.analytic,?_,cont.growth,
    series_lower cont hδ one hb bound conv,hb,b_summable hb bound,
    fun hs _ => series_logDeriv cont one hb bound conv hs⟩⟩
  rw [cont.one]
  exact ofReal_ne_zero.mpr hk.ne'

end RootSieve.PrimeSeries
