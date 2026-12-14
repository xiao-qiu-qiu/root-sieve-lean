import LandauVolume

noncomputable section
namespace RootSieve.Landau
open Finset Module NumberField NumberField.InfinitePlace NumberField.mixedEmbedding
  NumberField.Units dirichletUnitTheorem fundamentalCone
open scoped Classical

variable {K : Type*} [Field K] [NumberField K]

theorem place_le (x : mixedSpace K) (w : InfinitePlace K) : normAtPlace w x ≤ ‖x‖ := by
  rw [norm_eq_sup'_normAtPlace]
  exact le_sup' (f := fun w => normAtPlace w x) (mem_univ w)

theorem place_change (x y : mixedSpace K) (w : InfinitePlace K) :
    normAtPlace w y - normAtPlace w x ≤ dist x y := by
  have h := normAtPlace_add_le w (y - x) x
  rw [sub_add_cancel] at h
  rw [dist_comm, dist_eq_norm]
  exact (sub_le_iff_le_add.mpr h).trans (place_le _ _)

private theorem log_change {a b d : ℝ} (ap : 0 < a) (dp : 0 < d) (half : d ≤ 1 / 2)
    (upper : b - a ≤ d * a) (lower : a - b ≤ d * a) :
    0 < b ∧ |Real.log b - Real.log a| ≤ 2 * d := by
  have half' : a / 2 ≤ b := by nlinarith
  have bp : 0 < b := by linarith
  refine ⟨bp, abs_le.mpr ⟨?_, ?_⟩⟩
  · have h := Real.log_le_sub_one_of_pos (div_pos ap bp)
    rw [Real.log_div ap.ne' bp.ne'] at h
    have : a / b ≤ 1 + 2*d := (div_le_iff₀ bp).mpr (by nlinarith)
    linarith
  · have h := Real.log_le_sub_one_of_pos (div_pos bp ap)
    rw [Real.log_div bp.ne' ap.ne'] at h
    have : b / a ≤ 1 + d := (div_le_iff₀ ap).mpr (by nlinarith)
    linarith

omit [NumberField K] in
private theorem mult_bound (w : InfinitePlace K) : (w.mult : ℝ) ≤ 2 := by
  unfold InfinitePlace.mult
  split <;> norm_num

theorem chart_change (K : Type*) [Field K] [NumberField K] :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ (u : realSpace K) (x y : mixedSpace K) (d : ℝ),
      expMapBasis u = normAtAllPlaces x → 0 < d → d ≤ 1 / 2 →
      (∀ w : InfinitePlace K, dist x y ≤ d * normAtPlace w x) →
      ∃ v : realSpace K, expMapBasis v = normAtAllPlaces y ∧ ‖v - u‖ ≤ L * d := by
  let e := (completeBasis K).equivFunL
  refine ⟨1 + ‖e.toContinuousLinearMap‖ * 4, by simp, ?_⟩
  intro u x y d eq dp half close
  have h (w : InfinitePlace K) : 0 < normAtPlace w y ∧
      |Real.log (normAtPlace w y) - Real.log (normAtPlace w x)| ≤ 2*d := by
    have pos := expMapBasis_pos u w
    rw [eq] at pos
    exact log_change pos dp half ((place_change x y w).trans (close w))
      ((place_change y x w).trans (by rw [dist_comm]; exact close w))
  let v := e (expMap.symm (normAtAllPlaces y))
  refine ⟨v, ?_, ?_⟩
  · change expMap (e.symm (e _)) = _
    rw [ContinuousLinearEquiv.symm_apply_apply]
    exact expMap.right_inv (by rw [expMap_target, Set.mem_univ_pi]; exact fun w => (h w).1)
  have inv : e (expMap.symm (normAtAllPlaces x)) = u := by
    rw [← eq, expMapBasis_apply, expMap.left_inv (by rw [expMap_source]; trivial)]
    exact e.apply_symm_apply u
  have bound : ‖expMap.symm (normAtAllPlaces y) - expMap.symm (normAtAllPlaces x)‖ ≤ 4*d := by
    apply (pi_norm_le_iff_of_nonempty _).mpr
    intro w
    rw [Pi.sub_apply, expMap_symm_apply, expMap_symm_apply, ← mul_sub, Real.norm_eq_abs,
      abs_mul, Nat.abs_cast]
    exact (mul_le_mul (mult_bound w) (h w).2 (abs_nonneg _) (by norm_num)).trans_eq (by ring)
  unfold v
  rw [← inv, ← map_sub]
  exact (e.toContinuousLinearMap.le_opNorm _).trans
    ((mul_le_mul_of_nonneg_left bound (norm_nonneg e.toContinuousLinearMap)).trans
      (by linarith only [dp]))

theorem place_ratio (K : Type*) [Field K] [NumberField K] :
    ∃ B : ℝ, 0 < B ∧ ∀ x ∈ sector K 0, ∀ w : InfinitePlace K, ‖x‖ ≤ B * normAtPlace w x := by
  let e := (completeBasis K).equivFunL.symm.toContinuousLinearMap
  let A := ‖e‖
  refine ⟨Real.exp (2*A), Real.exp_pos _, ?_⟩
  rintro x ⟨u, hu, eq⟩ w
  let v : realSpace K := fun i => if i = w₀ then 0 else u i
  have small : ‖v‖ ≤ 1 := by
    apply (pi_norm_le_iff_of_nonempty _).mpr
    intro i
    by_cases h : i = w₀
    · simp [v, h]
    have hi : u i ∈ Set.Ico (-(0 : ℝ)) (1+0) := by
      simpa only [ite_eq_right h] using (Set.mem_univ_pi.mp hu i)
    simpa [v, h, Real.norm_eq_abs, abs_le] using
      (show -1 ≤ u i ∧ u i ≤ 1 from ⟨by linarith [hi.1], by linarith [hi.2]⟩)
  have logBound (i : InfinitePlace K) : |(↑i.mult : ℝ)⁻¹ * (e v) i| ≤ A := by
    have hm : (1 : ℝ) ≤ i.mult := one_le_mult
    rw [abs_mul, abs_inv, Nat.abs_cast]
    refine (mul_le_of_le_one_left (abs_nonneg _) (inv_le_one_of_one_le₀ hm)).trans ?_
    rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm (e v) i).trans ((e.le_opNorm v).trans
      (mul_le_of_le_one_right (norm_nonneg _) small))
  rw [norm_eq_sup'_normAtPlace]
  apply sup'_le
  intro i _
  change normAtAllPlaces x i ≤ _ * normAtAllPlaces x w
  rw [← eq, expMapBasis_apply'' u]
  change Real.exp (u w₀) * expMap (e v) i ≤ _ * (Real.exp (u w₀) * expMap (e v) w)
  rw [mul_left_comm, expMap_apply, expMap_apply, ← Real.exp_add (2*A)]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le
  linarith only [(abs_le.mp (logBound i)).2, (abs_le.mp (logBound w)).1]

theorem sector_mono {e f : ℝ} (h : e ≤ f) : sector K e ⊆ sector K f := by
  refine Set.preimage_mono (Set.image_mono ?_)
  intro u hu
  apply Set.mem_univ_pi.mpr
  intro i
  have hi := Set.mem_univ_pi.mp hu i
  split_ifs at hi ⊢
  · exact le_trans hi h
  · exact ⟨(neg_le_neg h).trans hi.1, hi.2.trans_le (by linarith)⟩

theorem box_change {u v : realSpace K} {e d : ℝ} (h : u ∈ box K e) (le : ‖v-u‖ ≤ d) :
    v ∈ box K (e + d) := by
  apply Set.mem_univ_pi.mpr
  intro i
  have hi := Set.mem_univ_pi.mp h i
  have change := (pi_norm_le_iff_of_nonempty _).mp le i
  rw [Pi.sub_apply, Real.norm_eq_abs, abs_le] at change
  split_ifs at hi ⊢
  · change u i ≤ e at hi
    exact (show v i ≤ e + d by linarith)
  · exact ⟨by linarith [hi.1], by linarith [hi.2]⟩

theorem perturb (K : Type*) [Field K] [NumberField K] (R : ℝ) (rp : 0 < R) :
    ∃ B L : ℝ, 0 < B ∧ 1 ≤ L ∧ ∀ d : ℝ, 0 < d → d ≤ 1 / 2 →
    ∀ e : ℝ, e ≤ 0 → ∀ x ∈ sector K e, ∀ y : mixedSpace K, dist x y ≤ R * d ^ 2 →
      y ∈ sector K (e + L*d) ∨ ‖x‖ ≤ B*d := by
  obtain ⟨A, ap, hA⟩ := place_ratio K
  obtain ⟨L, lp, hL⟩ := chart_change K
  refine ⟨A * R, L, by positivity, lp, ?_⟩
  intro d dp half e he x hx y close
  by_cases low : ‖x‖ ≤ A * R * d
  · exact Or.inr low
  apply Or.inl
  have relative (w : InfinitePlace K) : dist x y ≤ d * normAtPlace w x := by
    have bound := (lt_of_not_ge low).trans_le (hA x (sector_mono he hx) w)
    rw [mul_assoc] at bound
    have above := (mul_lt_mul_iff_right₀ ap).mp bound
    exact close.trans (by nlinarith only [mul_le_mul_of_nonneg_left above.le dp.le])
  obtain ⟨u, hu, eq⟩ := hx
  obtain ⟨v, hv, narrow⟩ := hL u x y d eq dp half relative
  exact ⟨v, box_change hu narrow, hv⟩

end RootSieve.Landau
