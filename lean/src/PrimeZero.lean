import PrimeDisc

open Real
noncomputable section
namespace RootSieve.PrimeSeries.Model
open H2ANT.AnalyticTools.ComplexAnalysis

variable {b : ℕ → ℝ} (m : Model b)

private theorem left_of_one {z : ℂ} (high : z.re ≤ 2) (zero : m.G z = 0) : z.re ≤ 1 :=
  le_of_not_gt fun lt => m.nonzero lt high zero

private theorem left_of_center {σ t : ℝ} (lo : 1 < σ) (hi : σ ≤ 1.5)
    (z : ℂ) (hz : z ∈ Metric.closedBall (atHeight σ t) (m.radius / 2)) (zero : m.G z = 0) :
    z.re ≤ (atHeight σ t).re := by
  have h := (Complex.abs_re_le_norm (z - atHeight σ t)).trans
    (show ‖z - atHeight σ t‖ ≤ m.radius / 2 by rw [← dist_eq_norm]; exact hz)
  rw [Complex.sub_re, realPart, abs_le] at h
  rw [realPart]
  exact (m.left_of_one (by linarith only [hi, h, m.radius_small]) zero).trans lo.le

theorem center {σ t L : ℝ} (h : m.Bound L) (shift : exp (-L) ≤ σ - 1)
    (hi : σ ≤ 1.5) (ht : |t| ≤ 2 * exp L) :
    -(logDeriv m.G (atHeight σ t)).re ≤ 4 / m.radius * (6*L) := by
  have lo : 1 < σ := by linarith only [shift, exp_pos (-L)]
  have top : σ ≤ 2 := by linarith
  have nz := m.nonzero (s := atHeight σ t) (by simpa) (by simpa)
  have result := landau_neg_re_logDeriv_center_le m.radius_pos (m.disc_analytic lo top) nz
    (fun z hz => h σ t shift top ht z (Metric.sphere_subset_closedBall hz))
    (m.left_of_center lo hi)
  rwa [Real.log_exp] at result

theorem center_zero {σ L : ℝ} {z : ℂ} (h : m.Bound L) (shift : exp (-L) ≤ σ - 1)
    (hi : σ ≤ 1.5) (ht : |z.im| ≤ 2 * exp L) (zero : m.G z = 0)
    (near : σ - z.re ≤ m.radius / 2) (left : z.re ≤ 1) :
    -(logDeriv m.G (atHeight σ z.im)).re ≤ 4 / m.radius * (6*L) - 1 / (σ - z.re) := by
  have lo : 1 < σ := by linarith only [shift, exp_pos (-L)]
  have top : σ ≤ 2 := by linarith
  have nz := m.nonzero (s := atHeight σ z.im) (by simpa) (by simpa)
  have mem : z ∈ Metric.closedBall (atHeight σ z.im) (m.radius / 2) := by
    rw [Metric.mem_closedBall, Complex.dist_of_im_eq (by simp), realPart, Real.dist_eq,
      abs_of_nonpos (by linarith : z.re - σ ≤ 0), neg_sub]
    exact near
  have result := landau_neg_re_logDeriv_center_le_sub_zero m.radius_pos
    (m.disc_analytic lo top) nz
    (fun w hw => h σ z.im shift top ht w (Metric.sphere_subset_closedBall hw))
    (m.left_of_center lo hi) mem zero
  have eq : atHeight σ z.im - z = ((σ - z.re : ℝ) : ℂ) := by
    apply Complex.ext <;> simp
  rwa [Real.log_exp, eq, ← Complex.ofReal_inv, Complex.ofReal_re, ← one_div] at result

private theorem pole_sum {σ r t : ℝ} (rp : 0 < r) (away : r / 2 ≤ |t|) :
    4 * pole σ t + pole σ (2*t) ≤ 10/r := by
  have h2 : r / 2 ≤ |2*t| := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
  have a := pole_le (σ := σ) (half_pos rp) away
  have b := pole_le (σ := σ) (half_pos rp) h2
  rw [show 1 / (r / 2) = 2/r by ring] at a b
  rw [show 10/r = 5 * (2/r) by ring]
  linarith only [a, b]

theorem exclude {r L u : ℝ} (rp : 0 < r) (h : m.Bound L) (shift : exp (-L) ≤ u)
    (thin : u ≤ m.radius / 4) (narrow : u ≤ r/100) (cost : u*L ≤ m.radius / 2000)
    {z : ℂ} (ht : |z.im| ≤ exp L) (left : z.re ≤ 1) (right : 1 - u/10 ≤ z.re)
    (away : r / 2 ≤ |z.im|) : m.G z ≠ 0 := by
  intro zero
  have up := (exp_pos _).trans_le shift
  let σ := 1 + u
  have eq : σ - 1 = u := by unfold σ; ring
  have lo : 1 < σ := by linarith
  have hi : σ ≤ 1.5 := by linarith only [eq, thin, m.radius_small]
  have le : exp (-L) ≤ σ - 1 := shift.trans_eq eq.symm
  have h0 := m.center h le hi (show |(0 : ℝ)| ≤ 2 * exp L by rw [abs_zero]; positivity)
  have h1 := m.center_zero h le hi (show |z.im| ≤ 2 * exp L by linarith [exp_pos L]) zero
    (by linarith only [eq, right, thin, up]) left
  have h2 := m.center h le hi (show |2*z.im| ≤ 2 * exp L by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith)
  have p := m.positivity lo (by linarith) z.im
  rw [eq] at p
  have bound : 4 / (σ - z.re) ≤ 3/u + 10/r + 8 * (4 / m.radius * (6*L)) := by
    rw [show 4 / (σ - z.re) = 4 * (1 / (σ - z.re)) by ring, show 3/u = 3*(1/u) by ring]
    linarith only [h0, h1, h2, p, pole_sum (σ := σ) rp away]
  have big : 3.5 ≤ u * (4 / (σ - z.re)) := by
    rw [← mul_div_assoc, le_div_iff₀ (by linarith only [lo, left])]
    linarith only [up, eq, right]
  have first : u * (3/u) = 3 := mul_div_cancel₀ _ up.ne'
  have second : u * (10/r) ≤ 0.1 := by
    rw [← mul_div_assoc, div_le_iff₀ rp]
    linarith only [narrow]
  have third : u * (8 * (4 / m.radius * (6*L))) ≤ 0.1 := by
    have hp := m.radius_pos
    field_simp
    linarith only [cost, hp]
  linarith only [big, mul_le_mul_of_nonneg_left bound up.le, first, second, third]

end RootSieve.PrimeSeries.Model
