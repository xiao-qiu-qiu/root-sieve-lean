import TransferError
import JacobsthalBoundaryKernel
import JacobsthalAbel

namespace RootSieve.Signed
open Real Finset Filter Polynomial MeasureTheory AnalyticNumberTheory.SieveMethods
open Jacobsthal.BoundaryKernel

private theorem kernel_decreasing {l r : ℝ} (hl : 2 ≤ l) :
    AntitoneOn (kernel 1.01) (Set.Icc l r) := by
  intro x hx y _ hxy
  have xp : 0 < x := by linarith [hx.1]
  have yp := xp.trans_le hxy
  unfold kernel
  refine mul_le_mul ?_ (exp_le_exp.mpr ?_) (exp_pos _).le (by positivity)
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hxy (mul_pos xp yp).le]
  · exact neg_le_neg (mul_le_mul_of_nonneg_left (max_le_max hxy le_rfl) (by norm_num))

private theorem kernel_start (s : ℝ) :
    kernel 1.01 (max 2 (s - 1)) ≤ exp 1.01 * exp (-1.01 * max s 3) := by
  let l := max 2 (s - 1)
  have hl : 2 ≤ l := le_max_left _ _
  have lp : 0 < l := by linarith
  have frac : (l + 1) / l ^ 2 ≤ 1 := (div_le_one (by positivity)).mpr (by nlinarith)
  refine (mul_le_of_le_one_left (exp_pos _).le frac).trans ?_
  rw [← exp_add, exp_le_exp, ← Jacobsthal.BoundaryKernel.shifted s]
  change -(1.01 * max l 3) ≤ 1.01 + -1.01 * (l + 1)
  linarith [le_max_left l (3 : ℝ)]

private theorem kernel_quadrature (P : Finset ℕ) (x m : ℕ → ℝ) {s b E : ℝ}
    (hl : max 2 (s - 1) ≤ b) (hm : ∀ p ∈ P, 0 ≤ m p)
    (hx : ∀ p ∈ P, x p ∈ Set.Icc (max 2 (s - 1)) b)
    (he : 0 ≤ E) (small : E * exp 1.01 ≤ 0.004)
    (hprefix : ∀ t ∈ Set.Icc (max 2 (s - 1)) b,
      (∑ p ∈ P with x p ≤ t, m p) ≤ t - max 2 (s - 1) + E) :
    (∑ p ∈ P, m p * kernel 1.01 (x p)) ≤ 0.999 * exp (-1.01 * max s 3) := by
  let l := max 2 (s - 1)
  have far : 2 ≤ l := le_max_left _ _
  have cont : ContinuousOn (kernel 1.01) (Set.Icc l b) := by
    intro t ht
    have ht0 : 0 < t := by linarith [ht.1]
    apply ContinuousAt.continuousWithinAt
    unfold kernel
    fun_prop (disch := positivity)
  have pre (t : ℝ) (ht : t ∈ Set.Icc l b) :
      (∑ p ∈ P with x p ≤ t, m p) ≤ (∫ _ : ℝ in l..t, (1 : ℝ)) + E := by
    simpa [intervalIntegral.integral_const] using hprefix t ht
  have quad := Jacobsthal.Abel.weighted_le (density := fun _ => 1) hl hx hm he
    continuousOn_const (fun _ _ => zero_le_one) cont
    (fun _ ht => nonnegative _ (by linarith [ht.1])) (kernel_decreasing far) pre
  simp only [one_mul, intervalIntegral.integral_of_le hl] at quad
  have nonneg : 0 ≤ᵐ[volume.restrict (Set.Ioi l)] kernel 1.01 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact nonnegative _ (by linarith [Set.mem_Ioi.mp ht])
  have main : (∫ t in Set.Ioc l b, kernel 1.01 t) ≤ 0.995 * exp (-1.01 * max s 3) := by
    refine (setIntegral_mono_set (s := Set.Ioc l b) (integrable_stronger far) nonneg
      (Eventually.of_forall fun _ ht => ht.1)).trans ?_
    simpa only [l, Jacobsthal.BoundaryKernel.shifted, neg_mul] using stronger_bound far
  have err := mul_le_mul_of_nonneg_left (kernel_start s) he
  refine quad.trans ?_
  linarith only [main, err, mul_le_mul_of_nonneg_right small (exp_pos (-1.01 * max s 3)).le]

private theorem boundary_discrepancy {h u v E : ℝ} (R : Table)
    (hu : 0 < u) (uv : u ≤ v) (vh : 2 * v ≤ h) (he : 0 ≤ E)
    (disc : ∀ y ∈ Set.Icc u v, |(∑ p ∈ band y v, atom R p) - (1/y - 1/v)| ≤ E)
    {l t : ℝ} (hl : h/v - 1 ≤ l) (hlt : l ≤ t) (ht : t ≤ h/u - 1) :
    (∑ p ∈ (band u v).filter (fun p : ℕ => (h - log p) / log p ∈ Set.Icc l t), h * atom R p) ≤
      t - l + 2 * h * E := by
  let x (p : ℕ) := (h - log p) / log p
  have vp := hu.trans_le uv
  have hp : 0 < h := by linarith
  have xpos (p : ℕ) (hmem : p ∈ band u v) : h/v - 1 ≤ x p := by
    obtain ⟨_, lo, hi⟩ := mem_band.mp hmem
    unfold x
    rw [sub_div, div_self (hu.trans_le lo).ne']
    exact sub_le_sub (div_le_div_of_nonneg_left hp.le (hu.trans_le lo) hi.le) le_rfl
  have cum (z : ℝ) (hz : z ∈ Set.Icc (h/v - 1) (h/u - 1)) :
      |(∑ p ∈ (band u v).filter (fun p => x p ≤ z), atom R p) -
        1/h * (z - (h/v - 1))| ≤ E := by
    have low : h/v ≤ z + 1 := by linarith [hz.1]
    have high : z + 1 ≤ h/u := by linarith [hz.2]
    have zp := (div_pos hp vp).trans_le low
    have y : h/(z + 1) ∈ Set.Icc u v := by
      rw [Set.mem_Icc, le_div_iff₀ zp, div_le_iff₀ zp]
      constructor <;> linarith [(le_div_iff₀ hu).mp high, (div_le_iff₀ vp).mp low]
    have eq : (band u v).filter (fun p => x p ≤ z) = band (h/(z + 1)) v := by
      ext p
      simp only [mem_filter, mem_band, x]
      constructor
      · rintro ⟨⟨prime, lo, hi⟩, le⟩
        refine ⟨prime, (div_le_iff₀ zp).mpr ?_, hi⟩
        linarith [(div_le_iff₀ (hu.trans_le lo)).mp le]
      · rintro ⟨prime, lo, hi⟩
        refine ⟨⟨prime, y.1.trans lo, hi⟩, (div_le_iff₀ (hu.trans_le (y.1.trans lo))).mpr ?_⟩
        linarith [(div_le_iff₀ zp).mp lo]
    rw [eq, show 1/h * (z - (h/v - 1)) = 1/(h/(z + 1))-1/v by field_simp; ring]
    exact disc _ y
  have err := (abs_le.mp (finite_interval_discrepancy_of_cumulative (band u v) x (atom R)
    he xpos cum hl hlt ht)).2
  rw [← mul_sum]
  have bound := mul_le_mul_of_nonneg_left err hp.le
  rw [mul_sub, ← mul_assoc, mul_one_div_cancel hp.ne', one_mul] at bound
  linarith only [bound]

private theorem boundary_sum (R : Table) {h u v E : ℝ}
    (hu : 0 < u) (uv : u ≤ v) (vh : 2 * v ≤ h) (uh : 3 * u ≤ h)
    (he : 0 ≤ E) (small : 2 * h * E * exp 1.01 ≤ 0.004)
    (disc : ∀ y ∈ Set.Icc u v, |(∑ p ∈ band y v, atom R p) - (1/y - 1/v)| ≤ E) :
    (∑ p ∈ (band u v).filter (fun p : ℕ => 2 ≤ (h - log p) / log p),
      (R p).card * (weight h p * exp (-1.01 * max ((h - log p) / log p) 3))) ≤
      0.999 * exp (-1.01 * max (h / v) 3) := by
  let x (p : ℕ) := (h - log p) / log p
  let P := (band u v).filter (fun p : ℕ => 2 ≤ x p)
  let l := max 2 (h/v - 1)
  have hp : 0 < h := by linarith
  have hl : l ≤ h/u - 1 :=
    max_le (by linarith [(le_div_iff₀ hu).mpr uh])
      (sub_le_sub (div_le_div_of_nonneg_left hp.le hu uv) le_rfl)
  have hx (p : ℕ) (hmem : p ∈ P) : x p ∈ Set.Icc l (h/u - 1) := by
    obtain ⟨hb, h2⟩ := mem_filter.mp hmem
    obtain ⟨_, lo, hi⟩ := mem_band.mp hb
    refine ⟨max_le h2 ?_, ?_⟩ <;> unfold x <;> rw [sub_div, div_self (hu.trans_le lo).ne']
    · exact sub_le_sub (div_le_div_of_nonneg_left hp.le (hu.trans_le lo) hi.le) le_rfl
    · exact sub_le_sub (div_le_div_of_nonneg_left hp.le hu lo) le_rfl
  have hpre (t : ℝ) (ht : t ∈ Set.Icc l (h/u - 1)) :
      (∑ p ∈ P with x p ≤ t, h * atom R p) ≤ t - l + 2 * h * E := by
    have eq : P.filter (fun p => x p ≤ t) = (band u v).filter (fun p => x p ∈ Set.Icc l t) := by
      ext p
      constructor
      · intro hmem
        obtain ⟨hP, ht'⟩ := mem_filter.mp hmem
        exact mem_filter.mpr ⟨(mem_filter.mp hP).1, (hx p hP).1, ht'⟩
      · intro hmem
        obtain ⟨hb, hlow, hhigh⟩ := mem_filter.mp hmem
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨hb, (le_max_left _ _).trans hlow⟩, hhigh⟩
    rw [eq]
    exact boundary_discrepancy R hu uv vh he disc (le_max_right _ _) ht.1 ht.2
  refine le_trans ?_ (kernel_quadrature P x (fun p => h * atom R p) hl ?_ hx
    (by positivity) small hpre)
  · refine le_of_eq (sum_congr rfl fun p hmem => ?_)
    obtain ⟨hprime, lo, hi⟩ := mem_band.mp (mem_filter.mp hmem).1
    have lp := hu.trans_le lo
    have gap : 0 < h - log p := by linarith
    have pp : 0 < (p : ℝ) := by exact_mod_cast hprime.pos
    unfold weight atom kernel x
    rw [neg_mul]
    field_simp
    ring
  · intro p hmem
    have lp := hu.trans_le (mem_band.mp (mem_filter.mp hmem).1).2.1
    unfold atom
    positivity

/-- Contraction of the weighted row restricted to children with parameter at least two. -/
theorem boundary_row {f : ℤ[X]} (hf : NoFixedPrime f)
    (q1 : BandQ1 (fun p => (rootsAt f p).card)) :
    ∀ᶠ h : ℝ in atTop, ∀ (R : Table) (v : ℝ), Full f R → bottom h ≤ v → 2 * v ≤ h →
      (∑ p ∈ (band (bottom h) v).filter (fun p : ℕ => 2 ≤ (h - log p) / log p),
        (R p).card * (weight h p * exp (-1.01 * max ((h - log p) / log p) 3))) ≤
      0.999 * exp (-1.01 * max (h / v) 3) := by
  obtain ⟨C, hc, hC⟩ := weighted_band_mass _ f.natDegree (fun _ hp => (local_bounds hf hp).1)
    q1 4
  obtain ⟨Y, hy⟩ := eventually_atTop.mp hC
  filter_upwards [bottom_square, eventually_gt_atTop (0 : ℝ), eventually_ge_atTop (Y^2),
    tendsto_log_atTop.eventually_ge_atTop 1, eventually_ge_atTop (500 * C * exp 1.01)]
    with h hb hp hY hlog hbig R v full uv vh
  have uh : 3 * bottom h ≤ h := by
    rw [bottom, ← mul_div_assoc, div_le_iff₀ (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_left hlog hp.le, hp]
  have small : 2 * h * (C / h ^ 2) * exp 1.01 ≤ 0.004 := by
    field_simp
    linarith only [hbig]
  apply boundary_sum R hb.1 uv vh uh (by positivity) small
  intro y hmem
  have hpos := hb.1.trans_le hmem.1
  have sq := hb.2.trans (pow_le_pow_left₀ hb.1.le hmem.1 2)
  have yy : Y ≤ y := by nlinarith
  have eq : (∑ p ∈ band y v, atom R p) = ∑ p ∈ band y v,
      ((rootsAt f p).card : ℝ) / p / log p := by
    apply sum_congr rfl
    intro p hmem'
    rw [atom, full p (mem_band.mp hmem').1]
  rw [eq, band_eq]
  apply (hy y yy v hmem.2).trans
  exact div_le_div_of_nonneg_left hc.le (by positivity)
    ((pow_le_pow_left₀ hp.le sq 2).trans_eq (by ring))

end RootSieve.Signed
