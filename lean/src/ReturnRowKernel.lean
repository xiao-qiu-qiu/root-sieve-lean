import JacobsthalQuadrature

namespace RootSieve.Signed
open Real MeasureTheory Filter Jacobsthal Jacobsthal.Signed.Node
noncomputable section

def envelope (i : Bool) (s : ℝ) := if i then Tilt.Hplus s else Tilt.Hneg s

def budget (i : Bool) (b h v : ℝ) := (b / h) ^ (1.04 : ℝ) * envelope i (h / v)

theorem envelope_pos (i : Bool) (s : ℝ) : 0 < envelope i s := by
  cases i
  · exact mul_pos (by norm_num) (Tilt.minus_pos _)
  · exact exp_pos _

namespace ReturnRow

def start (i : Bool) (s : ℝ) := if i then s - 1 else max 3 (s - 1)

theorem start_ge {i : Bool} {s : ℝ} (hs : (if i then 3 else 2 : ℝ) ≤ s) : 2 ≤ start i s := by
  unfold start
  split <;> split_ifs at hs <;> linarith [le_max_left (3 : ℝ) (s - 1)]

/-- Real-parameter form of the tilted live integral in JacobsthalQuadrature. -/
theorem live_integral_bound {i : Bool} {s z : ℝ} (hs : (if i then 3 else 2 : ℝ) ≤ s)
    (hz : start i s ≤ z) :
    (∫ t in start i s..z, logDensity t * liveFactor i t) ≤ 0.999 * envelope i s := by
  let F (t : ℝ) := Tilt.kernel t * (if i then Tilt.Hneg t else Tilt.Hplus t)
  have hi : IntegrableOn F (Set.Ioi (start i s)) ∧
      (∫ t in Set.Ioi (start i s), F t) < 0.999 * envelope i s := by
    cases i
    · exact ⟨(Tilt.odd_compare _).1, Tilt.odd_bound _⟩
    · exact ⟨(Tilt.even_compare hs).1, Tilt.even_bound hs⟩
  have far := start_ge hs
  have eq : Set.EqOn (fun t => logDensity t * liveFactor i t) F (Set.Ioc (start i s) z) :=
    fun _ ht => tilted_density _ (by linarith [ht.1])
  rw [intervalIntegral.integral_of_le hz, setIntegral_congr_fun measurableSet_Ioc eq]
  refine le_trans ?_ hi.2.le
  refine setIntegral_mono_set hi.1 ?_ (Eventually.of_forall fun _ ht => ht.1)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have tp : 0 < t := by linarith [Set.mem_Ioi.mp ht]
  unfold F
  rw [← tilted_density _ tp]
  exact mul_nonneg (by unfold logDensity; positivity) (liveFactor_positive _ tp).le

theorem power_bound {t : ℝ} (ht : 1 ≤ t) : (1 + 1/t) ^ (3.04 : ℝ) ≤ 16 := by
  have tp : 0 < t := by linarith
  have le : 1 + 1/t ≤ 2 := by linarith [(div_le_one tp).mpr ht]
  refine (rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right (by positivity))
    (by norm_num : (3.04 : ℝ) ≤ (4 : ℕ))).trans ?_
  rw [rpow_natCast]
  exact (pow_le_pow_left₀ (by positivity) le 4).trans (by norm_num)

/- The next endpoint comparisons adapt JacobsthalEndpoint to real parameters. -/
private theorem upper_endpoint (s : ℝ) : Tilt.Hneg (s - 1) ≤ 18 * Tilt.Hplus s := by
  let t := max 3 (s - 1 - 1)
  have h3 : 3 ≤ t := le_max_left _ _
  have tp : 0 < t := by linarith
  have coeff : 1.02 * (1 + 1/t) / t ≤ 2 := by
    rw [div_le_iff₀ tp]
    linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 3) h3]
  have shift : exp (-t) ≤ 9 * exp (-s) := by
    have two : exp 2 ≤ 9 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, exp_add, ← sq]
      exact (pow_le_pow_left₀ (exp_pos _).le exp_one_lt_three.le 2).trans (by norm_num)
    have lower : s - 1 - 1 ≤ t := le_max_right _ _
    refine (exp_le_exp.mpr (show -t ≤ 2 + -s by linarith)).trans ?_
    rw [exp_add]
    exact mul_le_mul_of_nonneg_right two (exp_pos _).le
  change 1.02 * ((1 + 1/t) * exp (-t) / t) ≤ 18 * exp (-s)
  convert mul_le_mul coeff shift (exp_pos _).le (by norm_num) using 1 <;> ring

private theorem lower_endpoint (s : ℝ) :
    Tilt.Hplus (max 3 (s - 1)) ≤ max 3 (s - 1) * Tilt.Hneg s := by
  let t := max 3 (s - 1)
  have tp : 0 < t := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have coeff : 1 ≤ 1.02 * (1 + 1/t) := by linarith [show 0 < 1/t by positivity]
  change exp (-t) ≤ t * (1.02 * ((1 + 1/t) * exp (-t) / t))
  refine (le_mul_of_one_le_left (exp_pos _).le coeff).trans_eq ?_
  field_simp

theorem live_start_bound {i : Bool} {s h : ℝ} (hs : (if i then 3 else 2 : ℝ) ≤ s)
    (hh : 18 ≤ h) (sh : s ≤ h) :
    liveFactor i (start i s) ≤ 16 * h * envelope i s := by
  have power := power_bound (show 1 ≤ start i s by linarith [start_ge hs])
  cases i
  · have le : max 3 (s-1) ≤ h := max_le (by linarith) (by linarith)
    have endpt := (lower_endpoint s).trans
      (mul_le_mul_of_nonneg_right le (envelope_pos false s).le)
    rw [mul_assoc]
    exact mul_le_mul power endpt (exp_pos _).le (by norm_num)
  · have endpt := (upper_endpoint s).trans (mul_le_mul_of_nonneg_right hh (exp_pos _).le)
    rw [mul_assoc]
    exact mul_le_mul power endpt (envelope_pos false _).le (by norm_num)

end ReturnRow
end
end RootSieve.Signed
