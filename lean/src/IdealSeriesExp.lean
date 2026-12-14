import IdealSeriesDeriv

noncomputable section
namespace RootSieve.PrimeSeries
open Complex Filter LSeries
open scoped Topology

variable {w b : ℕ → ℝ} {κ δ D : ℝ}

theorem series_exp (cont : Landau.Continuation w κ δ) (one : w 1 = 1)
    (hb : ∀ n, 0 ≤ b n) (bound : ∀ n, b n ≤ D * ArithmeticFunction.vonMangoldt n)
    (conv : ∀ n : ℕ, (∑ d ∈ n.divisorsAntidiagonal, w d.1 * b d.2) = w n * Real.log n)
    {s : ℂ} (hs : 1 < s.re) :
    LSeries (coeff w) s = exp (LSeries (coeff (primitiveCoeff b)) s) := by
  let F := LSeries (coeff (primitiveCoeff b))
  let Z := LSeries (coeff w)
  let H (z : ℂ) := Z z * exp (-F z)
  let U := {z : ℂ | 1 < z.re}
  have openU : IsOpen U := isOpen_lt continuous_const continuous_re
  have connected : IsPreconnected U :=
    (convex_halfSpace_gt reCLM.isLinear 1).isPreconnected
  have zero (z : ℂ) (hz : z ∈ U) : HasDerivAt H 0 z := by
    change 1 < z.re at hz
    have dz := series_deriv cont hb bound conv hz
    have df := LSeries_hasDerivAt (s := z) ((primitive_abscissa hb bound).trans_lt
      (by exact_mod_cast hz))
    rw [log_primitive hb bound] at df
    convert dz.mul df.neg.cexp using 1
    ring
  obtain ⟨a, same⟩ := openU.exists_is_const_of_deriv_eq_zero connected
    (show DifferentiableOn ℂ H U from fun z hz =>
      (zero z hz).differentiableAt.differentiableWithinAt)
    (fun z hz => (zero z hz).deriv)
  have zlim : Tendsto (fun x : ℝ => Z x) atTop (𝓝 1) := by
    simpa [coeff,one,Z] using LSeries.tendsto_atTop ((series_abscissa cont).trans_lt
      (show (1 : EReal) < ⊤ from by exact_mod_cast EReal.coe_lt_top (1 : ℝ)))
  have flim : Tendsto (fun x : ℝ => F x) atTop (𝓝 0) := by
    simpa [coeff,primitiveCoeff,F] using LSeries.tendsto_atTop
      ((primitive_abscissa hb bound).trans_lt
        (show (1 : EReal) < ⊤ from by exact_mod_cast EReal.coe_lt_top (1 : ℝ)))
  have limit : Tendsto (fun x : ℝ => H x) atTop (𝓝 1) := by
    simpa [H] using zlim.mul flim.neg.cexp
  have constant : Tendsto (fun x : ℝ => H x) atTop (𝓝 a) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    exact (same x hx).symm
  have eq := (same s hs).trans (tendsto_nhds_unique constant limit)
  unfold H at eq
  rw [exp_neg, ← div_eq_mul_inv, div_eq_one_iff_eq (exp_ne_zero _)] at eq
  exact eq

end RootSieve.PrimeSeries
