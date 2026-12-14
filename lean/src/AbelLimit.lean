import Convolution
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

namespace RootSieve
open Real Filter Finset MeasureTheory
open scoped Topology

noncomputable def sqDirichletTerm (w : ℕ → ℝ) (s : ℝ) (n : ℕ) : ℝ :=
  if Squarefree n then (∏ p ∈ n.primeFactors, w p) * exp (-s * log n) else 0

private theorem sq_mono {w : ℕ → ℝ} (hw : ∀ p, 0 ≤ w p) : Monotone (sqSum w) := by
  intro x y h
  exact sum_le_sum_of_subset_of_nonneg
    (filter_subset_filter _ (Icc_subset_Icc_right (Nat.floor_mono h)))
    (fun _ _ _ => prod_nonneg fun p _ => hw p)

private theorem extend_error {w : ℕ → ℝ} (hw : ∀ p, 0 ≤ w p) {a D : ℝ}
    (h : ∀ t : ℝ, 1 ≤ t → |sqSum w (exp t) - a * t| ≤ D) :
    ∃ C : ℝ, ∀ t : ℝ, 0 ≤ t → |sqSum w (exp t) - a * t| ≤ C := by
  refine ⟨max D (sqSum w (exp 1) + |a|), ?_⟩
  intro t ht
  rcases le_total 1 t with h1 | h1
  · exact (h t h1).trans (le_max_left _ _)
  have hn : 0 ≤ sqSum w (exp t) := sum_nonneg fun _ _ => prod_nonneg fun p _ => hw p
  refine (abs_sub _ _).trans (le_trans ?_ (le_max_right _ _))
  rw [abs_of_nonneg hn, abs_mul, abs_of_nonneg ht]
  exact add_le_add (sq_mono hw (exp_le_exp.mpr h1)) (mul_le_of_le_one_right (abs_nonneg _) h1)

private theorem gamma_moment :
    IntegrableOn (fun t : ℝ => exp (-t) * t) (Set.Ici 0) ∧
    (∫ t : ℝ in Set.Ici 0, exp (-t) * t) = 1 := by
  rw [integrableOn_Ici_iff_integrableOn_Ioi, integral_Ici_eq_integral_Ioi]
  have he := Real.Gamma_eq_integral (by norm_num : (0 : ℝ) < 1 + 1)
  have hi := Real.GammaIntegral_convergent (by norm_num : (0 : ℝ) < 1 + 1)
  have h2 : Real.Gamma (1 + 1) = 1 := by simpa using Real.Gamma_nat_eq_factorial 1
  rw [h2] at he
  simpa only [add_sub_cancel_right, rpow_one] using And.intro hi he.symm

private noncomputable def laplaceTerm (w : ℕ → ℝ) (s : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  if Squarefree n then (Set.Ici (s * log n)).indicator
    (fun y => (∏ p ∈ n.primeFactors, w p) * exp (-y)) t else 0

private theorem laplace_integral (w : ℕ → ℝ) {s : ℝ} (hs : 0 < s) (n : ℕ) :
    (∫ t : ℝ in Set.Ici 0, laplaceTerm w s n t) = sqDirichletTerm w s n := by
  by_cases hn : Squarefree n
  · have hlog : 0 ≤ log (n : ℝ) := log_nonneg (by exact_mod_cast Nat.pos_of_ne_zero hn.ne_zero)
    simp only [laplaceTerm, sqDirichletTerm, ite_eq_left hn]
    rw [setIntegral_indicator measurableSet_Ici,
      Set.inter_eq_right.mpr (Set.Ici_subset_Ici.mpr (mul_nonneg hs.le hlog)),
      integral_Ici_eq_integral_Ioi, integral_const_mul, integral_exp_neg_Ioi, neg_mul]
  · simp [laplaceTerm, sqDirichletTerm, hn]

private theorem laplace_finite (w : ℕ → ℝ) {s : ℝ} (hs : 0 < s) (t : ℝ) :
    HasSum (fun n => laplaceTerm w s n t) (exp (-t) * sqSum w (exp (t / s))) := by
  have hcut (n : ℕ) (hn : Squarefree n) :
      n ∈ Icc 1 ⌊exp (t / s)⌋₊ ↔ t ∈ Set.Ici (s * log n) := by
    have hn0 := Nat.pos_of_ne_zero hn.ne_zero
    rw [mem_Icc, and_iff_right (show 1 ≤ n from hn0), Nat.le_floor_iff (exp_pos _).le,
      ← log_le_iff_le_exp (by exact_mod_cast hn0 : 0 < (n : ℝ)), le_div_iff₀ hs, mul_comm]
    rfl
  let S := (Icc 1 ⌊exp (t / s)⌋₊).filter Squarefree
  have he : exp (-t) * sqSum w (exp (t / s)) = ∑ n ∈ S, laplaceTerm w s n t := by
    rw [sqSum, mul_sum]
    refine sum_congr rfl fun n hn => ?_
    obtain ⟨hbound, hsq⟩ := mem_filter.mp hn
    rw [laplaceTerm, ite_eq_left hsq, Set.indicator_of_mem ((hcut n hsq).mp hbound), mul_comm]
  rw [he]
  apply hasSum_sum_of_ne_finset_zero
  intro n hn
  by_cases hsq : Squarefree n
  · have hnot : t ∉ Set.Ici (s * log n) := fun ht =>
      hn (mem_filter.mpr ⟨(hcut n hsq).mpr ht, hsq⟩)
    rw [laplaceTerm, ite_eq_left hsq, Set.indicator_of_notMem hnot]
  · simp [laplaceTerm, hsq]

private theorem laplace_sum {w : ℕ → ℝ} (hw : ∀ p, 0 ≤ w p) {s : ℝ} (hs : 0 < s)
    (hi : IntegrableOn (fun t => exp (-t) * sqSum w (exp (t / s))) (Set.Ici 0)) :
    HasSum (sqDirichletTerm w s) (∫ t in Set.Ici 0, exp (-t) * sqSum w (exp (t / s))) := by
  have hm (n : ℕ) : Measurable (laplaceTerm w s n) := by
    unfold laplaceTerm
    by_cases hn : Squarefree n
    · simp only [ite_eq_left hn]
      exact (measurable_const.mul measurable_id.neg.exp).indicator measurableSet_Ici
    · simp [hn]
  have hpos (n : ℕ) (t : ℝ) : 0 ≤ laplaceTerm w s n t := by
    unfold laplaceTerm
    split
    · exact Set.indicator_nonneg (fun y _ => mul_nonneg
        (prod_nonneg fun p _ => hw p) (exp_pos _).le) _
    · exact le_rfl
  have hsum : HasSum (fun n => ∫ t in Set.Ici 0, laplaceTerm w s n t)
      (∫ t in Set.Ici 0, exp (-t) * sqSum w (exp (t / s))) := by
    apply hasSum_integral_of_dominated_convergence (laplaceTerm w s)
    · exact fun n => (hm n).aestronglyMeasurable
    · exact fun n => Eventually.of_forall fun t => by rw [Real.norm_eq_abs, abs_of_nonneg (hpos n t)]
    · exact Eventually.of_forall fun t => (laplace_finite w hs t).summable
    · exact hi.congr (Eventually.of_forall fun t => (laplace_finite w hs t).tsum_eq.symm)
    · exact Eventually.of_forall (laplace_finite w hs)
  simpa only [laplace_integral w hs] using hsum

private theorem abel_estimate {w : ℕ → ℝ} (hw : ∀ p, 0 ≤ w p) {a C : ℝ}
    (h : ∀ t : ℝ, 0 ≤ t → |sqSum w (exp t) - a * t| ≤ C) {s : ℝ} (hs : 0 < s) :
    Summable (sqDirichletTerm w s) ∧ |(∑' n, sqDirichletTerm w s n) - a / s| ≤ C := by
  let F (t : ℝ) := exp (-t) * sqSum w (exp (t / s))
  let G (t : ℝ) := exp (-t) * t * (a / s)
  have hg : IntegrableOn G (Set.Ici 0) := gamma_moment.1.mul_const _
  have hgi : (∫ t in Set.Ici 0, G t) = a / s := by
    unfold G
    rw [integral_mul_const, gamma_moment.2, one_mul]
  have hb : IntegrableOn (fun t : ℝ => exp (-t) * C) (Set.Ici 0) := by
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    exact (integrableOn_exp_neg_Ioi 0).mul_const C
  have herr : ∀ᵐ t ∂volume.restrict (Set.Ici (0 : ℝ)), ‖F t - G t‖ ≤ exp (-t) * C := by
    filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
    rw [Real.norm_eq_abs, show F t - G t = exp (-t) *
      (sqSum w (exp (t / s)) - a * (t / s)) by unfold F G; ring,
      abs_mul, abs_of_pos (exp_pos _)]
    exact mul_le_mul_of_nonneg_left (h _ (div_nonneg ht hs.le)) (exp_pos _).le
  have hm : Measurable F := measurable_id.neg.exp.mul
    ((sq_mono hw).measurable.comp (measurable_id.div_const s).exp)
  have hi : IntegrableOn F (Set.Ici 0) := by
    have he : IntegrableOn (fun t => F t - G t) (Set.Ici 0) :=
      hb.mono' (hm.aestronglyMeasurable.sub hg.aestronglyMeasurable) herr
    simpa only [Pi.add_def, sub_add_cancel] using he.add hg
  have hsummed := laplace_sum hw hs hi
  refine ⟨hsummed.summable, ?_⟩
  rw [hsummed.tsum_eq, ← hgi, ← integral_sub hi hg, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le hb herr).trans_eq ?_
  rw [integral_mul_const, integral_Ici_eq_integral_Ioi, integral_exp_neg_Ioi_zero, one_mul]

theorem sqDirichlet_summable {w : ℕ → ℝ} (hw : ∀ p, 0 ≤ w p) {a D : ℝ}
    (h : ∀ t : ℝ, 1 ≤ t → |sqSum w (exp t) - a * t| ≤ D) {s : ℝ} (hs : 0 < s) :
    Summable (sqDirichletTerm w s) := by
  obtain ⟨_, hC⟩ := extend_error hw h
  exact (abel_estimate hw hC hs).1

theorem sqDirichlet_limit {w : ℕ → ℝ} (hw : ∀ p, 0 ≤ w p) {a D : ℝ}
    (h : ∀ t : ℝ, 1 ≤ t → |sqSum w (exp t) - a * t| ≤ D) :
    Tendsto (fun s : ℝ => s * ∑' n, sqDirichletTerm w s n) (𝓝[>] 0) (𝓝 a) := by
  obtain ⟨C, hC⟩ := extend_error hw h
  have lim : Tendsto (fun s : ℝ => s * C) (𝓝[>] 0) (𝓝 0) := by
    have idlim : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa using idlim.mul_const C
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ lim
  filter_upwards [self_mem_nhdsWithin] with s hs
  change 0 < s at hs
  have he := mul_le_mul_of_nonneg_left (abel_estimate hw hC hs).2 hs.le
  rw [Real.norm_eq_abs, show s * (∑' n, sqDirichletTerm w s n) - a =
    s * ((∑' n, sqDirichletTerm w s n) - a / s) by rw [mul_sub, mul_div_cancel₀ _ hs.ne'],
    abs_mul, abs_of_pos hs]
  exact he

end RootSieve
