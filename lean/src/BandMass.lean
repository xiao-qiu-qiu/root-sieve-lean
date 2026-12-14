import Mathlib.NumberTheory.AbelSummation
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

namespace RootSieve
open Finset Filter Real MeasureTheory

def BandQ1 (ν : ℕ → ℕ) : Prop := ∀ A : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop,
  |(∑ p ∈ Nat.primesLE ⌊x⌋₊, (ν p : ℝ) * log p) - x| ≤ C * x / log x ^ A

private noncomputable def bandWeight (t : ℝ) := (t * log t)⁻¹

private theorem band_deriv {t : ℝ} (ht : 1 < t) :
    HasDerivAt bandWeight (-(log t + 1) / (t * log t) ^ 2) t := by
  have hn := (zero_lt_one.trans ht).ne'
  have d : HasDerivAt bandWeight (-(1 * log t + t * t⁻¹) / (t * log t) ^ 2) t :=
    ((hasDerivAt_id t).mul (Real.hasDerivAt_log hn)).inv (mul_ne_zero hn (log_pos ht).ne')
  simpa only [one_mul, mul_inv_cancel₀ hn] using d

private theorem band_point {a t s C : ℝ} {A : ℕ} (ha : 1 < a) (ha' : 1 ≤ log a)
    (ht : a ≤ t) (hc : 0 < C) (hs : |s - t| ≤ C * t / log t ^ (A + 1)) :
    |bandWeight t * s - (log t)⁻¹| ≤ C / log a ^ A ∧
    |deriv bandWeight t * s + (t⁻¹ / log t + t⁻¹ / log t ^ 2)| ≤
      (2 * C / log a ^ A) * (t⁻¹ / log t ^ 2) := by
  have ht1 := ha.trans_le ht
  have ht0 := zero_lt_one.trans ht1
  have hla := log_pos ha
  have hlt := log_pos ht1
  have hg := log_le_log (zero_lt_one.trans ha) ht
  have h1 := ha'.trans hg
  have bound : |s - t| ≤ C * t / (log a ^ A * log t) := by
    refine hs.trans (div_le_div_of_nonneg_left (by positivity) (by positivity) ?_)
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hla.le hg _) hlt.le
  constructor
  · rw [show bandWeight t * s - (log t)⁻¹ = (s - t) / (t * log t) by
          unfold bandWeight; field_simp,
        abs_div, abs_of_pos (mul_pos ht0 hlt)]
    refine (div_le_div_of_nonneg_right bound (by positivity : 0 ≤ t * log t)).trans ?_
    calc
      _ = (C / log a ^ A) / log t ^ 2 := by field_simp
      _ ≤ _ := div_le_self (by positivity) (one_le_pow₀ h1)
  · rw [(band_deriv ht1).deriv,
        show -(log t + 1) / (t * log t) ^ 2 * s + (t⁻¹ / log t + t⁻¹ / log t ^ 2) =
          -(s - t) * ((log t + 1) / (t * log t) ^ 2) by field_simp; ring,
        abs_mul, abs_neg, abs_of_pos (by positivity : 0 < (log t + 1) / (t * log t) ^ 2)]
    have kernel := div_le_div_of_nonneg_right
      (show log t + 1 ≤ 2 * log t by linarith) (sq_nonneg (t * log t))
    refine (mul_le_mul bound kernel (by positivity) (by positivity)).trans_eq ?_
    field_simp

private theorem band_integral {a b K : ℝ} (ha : 1 < a) (ha' : 1 ≤ log a) (hb : a ≤ b)
    (hk : 0 < K) (S : ℝ → ℝ) (hi : IntervalIntegrable (fun t => deriv bandWeight t * S t) volume a b)
    (h : ∀ t ≥ a, |deriv bandWeight t * S t + (t⁻¹ / log t + t⁻¹ / log t ^ 2)| ≤
      K * (t⁻¹ / log t ^ 2)) :
    |(∫ t in a..b, deriv bandWeight t * S t) +
      (log (log b) - log (log a) + ((log a)⁻¹ - (log b)⁻¹))| ≤ K := by
  have high (t : ℝ) (ht : t ∈ Set.uIcc a b) : 1 < t := by
    rw [Set.uIcc_of_le hb] at ht
    exact ha.trans_le ht.1
  have reg : ContinuousOn log (Set.uIcc a b) := fun t ht =>
    (Real.continuousAt_log (zero_lt_one.trans (high t ht)).ne').continuousWithinAt
  have inv : ContinuousOn (fun t : ℝ => t⁻¹) (Set.uIcc a b) :=
    (continuousOn_id' _).inv₀ fun t ht => (zero_lt_one.trans (high t ht)).ne'
  have first : ContinuousOn (fun t => t⁻¹ / log t) (Set.uIcc a b) :=
    inv.div reg fun t ht => (log_pos (high t ht)).ne'
  have second : ContinuousOn (fun t => t⁻¹ / log t ^ 2) (Set.uIcc a b) :=
    inv.div (reg.pow 2) fun t ht => pow_ne_zero 2 (log_pos (high t ht)).ne'
  have both : ContinuousOn (fun t => t⁻¹ / log t + t⁻¹ / log t ^ 2) (Set.uIcc a b) :=
    first.add second
  rw [← integral_inv_div_log ha (ha.trans_le hb), ← integral_inv_div_log_sq ha (ha.trans_le hb),
    ← intervalIntegral.integral_add first.intervalIntegrable second.intervalIntegrable,
    ← intervalIntegral.integral_add hi both.intervalIntegrable, ← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le hb ?_
    (second.intervalIntegrable.const_mul K)).trans ?_
  · apply Eventually.of_forall
    intro t ht
    rw [Real.norm_eq_abs]
    exact h t ht.1.le
  · rw [intervalIntegral.integral_const_mul, integral_inv_div_log_sq ha (ha.trans_le hb)]
    exact mul_le_of_le_one_right hk.le ((sub_le_self _ (inv_nonneg.mpr
      (log_pos (ha.trans_le hb)).le)).trans (inv_le_one_of_one_le₀ ha'))

theorem band_mass_Ioc (ν : ℕ → ℕ) (h : BandQ1 ν) (A : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ u : ℝ in atTop, ∀ v : ℝ, u ≤ v →
      |(∑ p ∈ Ioc ⌊exp u⌋₊ ⌊exp v⌋₊ with Nat.Prime p, (ν p : ℝ) / p) -
        (log v - log u)| ≤ C / u ^ A := by
  obtain ⟨C, hc, estimate⟩ := h (A + 1)
  obtain ⟨t₀, ht₀⟩ := eventually_atTop.mp estimate
  refine ⟨4 * C, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ), tendsto_exp_atTop.eventually_ge_atTop t₀]
    with u hu hu₀ v huv
  let c (p : ℕ) := if p.Prime then (ν p : ℝ) * log p else 0
  let S (t : ℝ) := ∑ p ∈ Icc 0 ⌊t⌋₊, c p
  have ha := one_lt_exp_iff.mpr (zero_lt_one.trans_le hu)
  have hal : 1 ≤ log (exp u) := by simpa using hu
  have hb := exp_le_exp.mpr huv
  have cost (t : ℝ) (ht : exp u ≤ t) := by
    have e := ht₀ t (hu₀.trans ht)
    rw [Nat.primesLE_eq_filter_range, Nat.range_succ_eq_Icc_zero, sum_filter] at e
    exact band_point (s := S t) ha hal ht hc e
  have dh : IntegrableOn (deriv bandWeight) (Set.Icc (exp u) (exp v)) := by
    apply ContinuousOn.integrableOn_Icc
    refine ContinuousOn.congr (f := fun t => -(log t + 1) / (t * log t) ^ 2) ?_
      (fun t ht => (band_deriv (ha.trans_le ht.1)).deriv)
    intro t ht
    have hn := (zero_lt_one.trans (ha.trans_le ht.1)).ne'
    have hd := pow_ne_zero 2 (mul_ne_zero hn (log_pos (ha.trans_le ht.1)).ne')
    apply ContinuousAt.continuousWithinAt
    fun_prop
  have hi := (intervalIntegrable_iff_integrableOn_Icc_of_le hb).mpr
    (integrableOn_mul_sum_Icc c (m := 0) (exp_pos _).le dh)
  have err := band_integral ha hal hb (K := 2 * C / log (exp u) ^ A)
    (by rw [log_exp]; have := zero_lt_one.trans_le hu; positivity) S hi (fun t ht => (cost t ht).2)
  have abel := sum_mul_eq_sub_sub_integral_mul c (f := bandWeight) (exp_pos _).le hb
    (fun _ ht => (band_deriv (ha.trans_le ht.1)).differentiableAt) dh
  rw [← intervalIntegral.integral_of_le hb] at abel
  have eq : (∑ p ∈ Ioc ⌊exp u⌋₊ ⌊exp v⌋₊ with Nat.Prime p, (ν p : ℝ) / p) =
      ∑ p ∈ Ioc ⌊exp u⌋₊ ⌊exp v⌋₊, bandWeight p * c p := by
    rw [sum_filter]
    apply sum_congr rfl
    intro p _
    by_cases hp : p.Prime
    · have hn := (log_pos (by exact_mod_cast hp.one_lt : 1 < (p : ℝ))).ne'
      simp only [bandWeight, c, hp, ite_true]
      field_simp
    · simp [c, hp]
  have left := (cost _ le_rfl).1
  have right := (cost _ hb).1
  rw [eq, abel, abs_le]
  simp only [log_exp, S, div_eq_mul_inv] at left right err ⊢
  constructor <;> linarith only [abs_le.mp left, abs_le.mp right, abs_le.mp err]

private theorem band_endpoint (w : ℕ → ℝ) (B : ℕ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hw : ∀ p : ℕ, p.Prime → a ≤ p → 0 ≤ w p ∧ w p ≤ B / a) :
    |(∑ p ∈ Nat.primesLE ⌊b⌋₊ with a ≤ (p : ℕ) ∧ (p : ℝ) < b, w p) -
      (∑ p ∈ Ioc ⌊a⌋₊ ⌊b⌋₊ with Nat.Prime p, w p)| ≤ B / a := by
  let P := Nat.primesLE ⌊b⌋₊
  let edge (t : ℝ) := ∑ p ∈ P with ((p : ℕ) : ℝ) = t, w p
  have bound (t : ℝ) (ht : a ≤ t) : 0 ≤ edge t ∧ edge t ≤ B / a := by
    by_cases he : ∃ p ∈ P, (p : ℝ) = t
    · obtain ⟨p, hp, rfl⟩ := he
      have one : (P.filter fun q : ℕ => (q : ℝ) = p) = {p} := by
        ext q
        simp only [mem_filter, Nat.cast_inj, mem_singleton]
        exact ⟨And.right, fun hq => ⟨hq.symm ▸ hp, hq⟩⟩
      unfold edge
      rw [one, sum_singleton]
      exact hw p (Nat.prime_of_mem_primesLE hp) ht
    · have empty : (P.filter fun p : ℕ => (p : ℝ) = t) = ∅ :=
        eq_empty_of_forall_notMem fun p hp => he ⟨p, (mem_filter.mp hp).1, (mem_filter.mp hp).2⟩
      unfold edge
      rw [empty, sum_empty]
      exact ⟨le_rfl, by positivity⟩
  have right : (Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime = P.filter (fun p : ℕ => a < (p : ℝ)) := by
    ext p
    rw [mem_filter, mem_Ioc, Nat.floor_lt ha.le, mem_filter, Nat.mem_primesLE]
    tauto
  have shift : (∑ p ∈ P with a ≤ (p : ℕ) ∧ (p : ℝ) < b, w p) + edge b =
      (∑ p ∈ P with a < (p : ℕ), w p) + edge a := by
    simp only [edge, sum_filter, ← sum_add_distrib]
    apply sum_congr rfl
    intro p hp
    have hp' := (Nat.le_floor_iff (ha.le.trans hab)).mp (Nat.le_of_mem_primesLE hp)
    rcases lt_or_eq_of_le hp' with lt | eq
    · rcases lt_trichotomy a (p : ℝ) with ha | ha | ha
      · simp [ha.le, ha, lt, lt.ne, ha.ne']
      · simp [ha, lt, lt.ne]
      · simp [ha.not_ge, ha.not_gt, ha.ne, lt.ne]
    · rcases lt_or_eq_of_le hab with h | h
      · simp [eq, h, h.ne']
      · simp [eq, h]
  rw [right, abs_le]
  constructor <;> linarith only [shift, bound a le_rfl, bound b hab]

/-- Uniform reciprocal mass on the real half-open intervals of Q6. -/
theorem band_mass (ν : ℕ → ℕ) (B : ℕ) (hν : ∀ p : ℕ, p.Prime → ν p ≤ B)
    (h : BandQ1 ν) (A : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ᶠ u : ℝ in atTop, ∀ v : ℝ, u ≤ v →
      |(∑ p ∈ Nat.primesLE ⌊exp v⌋₊ with exp u ≤ (p : ℕ) ∧ (p : ℝ) < exp v,
        (ν p : ℝ) / p) - (log v - log u)| ≤ C / u ^ A := by
  obtain ⟨C, hc, estimate⟩ := band_mass_Ioc ν h A
  refine ⟨B + C, by positivity, ?_⟩
  filter_upwards [estimate, eventually_gt_atTop (0 : ℝ),
    (isLittleO_pow_exp_pos_mul_atTop A zero_lt_one).bound one_pos] with u hu hu0 hs v huv
  simp only [one_mul, Real.norm_eq_abs, abs_of_pos (pow_pos hu0 A), abs_of_pos (exp_pos _)] at hs
  have edge := band_endpoint (fun p => (ν p : ℝ) / p) B (exp_pos u) (exp_le_exp.mpr huv)
    (fun p hp ht => ⟨by positivity, (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (exp_pos u) ht).trans
      (div_le_div_of_nonneg_right (Nat.cast_le.mpr (hν p hp)) (exp_pos u).le)⟩)
  refine (abs_sub_le _ _ _).trans (le_trans (add_le_add edge (hu v huv)) ?_)
  rw [add_div]
  exact add_le_add (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (pow_pos hu0 _) hs) le_rfl

private theorem weighted_band_integral {u v K : ℝ} (hu : 1 ≤ u) (huv : u ≤ v) (hk : 0 < K)
    (S : ℝ → ℝ) (hi : IntervalIntegrable (fun t => deriv (fun z => (log z)⁻¹) t * S t)
      volume (exp u) (exp v))
    (h : ∀ t ≥ exp u, |S t - (log (log t) - log u)| ≤ K) :
    |(∫ t in exp u..exp v, deriv (fun z => (log z)⁻¹) t * S t) -
      ((log v - log u + 1) / v - 1 / u)| ≤ K := by
  have hb := exp_le_exp.mpr huv
  have ha := one_lt_exp_iff.mpr (zero_lt_one.trans_le hu)
  have high (t : ℝ) (ht : t ∈ Set.uIcc (exp u) (exp v)) : 1 < t := by
    rw [Set.uIcc_of_le hb] at ht
    exact ha.trans_le ht.1
  let D (t : ℝ) := t⁻¹ / log t ^ 2
  let M (t : ℝ) := log (log t) - log u
  have regular : ContinuousOn D (Set.uIcc (exp u) (exp v)) := by
    intro t ht
    have hn := (zero_lt_one.trans (high t ht)).ne'
    have hl := pow_ne_zero 2 (log_pos (high t ht)).ne'
    unfold D
    apply ContinuousAt.continuousWithinAt
    fun_prop
  have model : ContinuousOn M (Set.uIcc (exp u) (exp v)) := by
    intro t ht
    have hn := (zero_lt_one.trans (high t ht)).ne'
    have hl := (log_pos (high t ht)).ne'
    unfold M
    apply ContinuousAt.continuousWithinAt
    fun_prop
  have hm : IntervalIntegrable (fun t => -D t * M t) volume (exp u) (exp v) :=
    (regular.neg.mul model).intervalIntegrable
  have primitive : (∫ t in exp u..exp v, -D t * M t) = (log v - log u + 1) / v - 1 / u := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => (M t + 1) / log t) _ hm]
    · simp [M]
    intro t ht
    have hn := (zero_lt_one.trans (high t ht)).ne'
    have hl := (log_pos (high t ht)).ne'
    have d := Real.hasDerivAt_log hn
    have dm := ((d.log hl).sub_const (log u)).add_const 1
    convert dm.div d hl using 1
    unfold D M
    field_simp
    ring
  rw [← primitive, ← intervalIntegral.integral_sub hi hm, ← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le hb ?_
    (regular.intervalIntegrable.const_mul K)).trans ?_
  · apply Eventually.of_forall
    intro t ht
    have hd : 0 ≤ D t := div_nonneg (inv_nonneg.mpr ((exp_pos u).trans ht.1).le) (sq_nonneg _)
    rw [Real.norm_eq_abs, deriv_inv_log_apply, neg_div]
    change |-(D t) * S t - -(D t) * M t| ≤ K * D t
    rw [← mul_sub, abs_mul, abs_neg, abs_of_nonneg hd, mul_comm K]
    exact mul_le_mul_of_nonneg_left (h t ht.1.le) hd
  · unfold D
    rw [intervalIntegral.integral_const_mul, integral_inv_div_log_sq ha (ha.trans_le hb),
      log_exp, log_exp]
    exact mul_le_of_le_one_right hk.le ((sub_le_self _ (inv_nonneg.mpr
      (zero_le_one.trans (hu.trans huv)))).trans (inv_le_one_of_one_le₀ hu))

theorem weighted_band_mass_Ioc (ν : ℕ → ℕ) (h : BandQ1 ν) (A : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ u : ℝ in atTop, ∀ v : ℝ, u ≤ v →
      |(∑ p ∈ Ioc ⌊exp u⌋₊ ⌊exp v⌋₊ with Nat.Prime p, (ν p : ℝ) / p / log p) -
        (1 / u - 1 / v)| ≤ C / u ^ A := by
  obtain ⟨C, hc, estimate⟩ := band_mass_Ioc ν h A
  refine ⟨2 * C, by positivity, ?_⟩
  filter_upwards [estimate, eventually_ge_atTop (1 : ℝ)] with u hu hu1 v huv
  have hb := exp_le_exp.mpr huv
  have hu0 := zero_lt_one.trans_le hu1
  have ha := one_lt_exp_iff.mpr hu0
  let c (p : ℕ) := if ⌊exp u⌋₊ < p ∧ p.Prime then (ν p : ℝ) / p else 0
  let S (t : ℝ) := ∑ p ∈ Icc 0 ⌊t⌋₊, c p
  have cost (t : ℝ) (ht : exp u ≤ t) : |S t - (log (log t) - log u)| ≤ C / u ^ A := by
    have ht0 := (exp_pos u).trans_le ht
    have e := hu (log t) ((le_log_iff_exp_le ht0).mpr ht)
    rw [exp_log ht0] at e
    have eq : (Icc 0 ⌊t⌋₊).filter (fun p => ⌊exp u⌋₊ < p ∧ Nat.Prime p) =
        (Ioc ⌊exp u⌋₊ ⌊t⌋₊).filter Nat.Prime := by
      ext p
      simp only [mem_filter, mem_Icc, Nat.zero_le, true_and, mem_Ioc]
      tauto
    rw [← eq, sum_filter] at e
    exact e
  have start : S (exp u) = 0 := by
    apply sum_eq_zero
    intro p hp
    exact ite_eq_right fun h => h.1.not_ge (mem_Icc.mp hp).2
  have dh : IntegrableOn (deriv (fun t => (log t)⁻¹)) (Set.Icc (exp u) (exp v)) := by
    apply ContinuousOn.integrableOn_Icc
    refine ContinuousOn.congr (f := fun t => -t⁻¹ / log t ^ 2) ?_ (fun _ _ => deriv_inv_log_apply)
    intro t ht
    have hn := ((exp_pos u).trans_le ht.1).ne'
    have hd := pow_ne_zero 2 (log_pos (ha.trans_le ht.1)).ne'
    apply ContinuousAt.continuousWithinAt
    fun_prop
  have hi := (intervalIntegrable_iff_integrableOn_Icc_of_le hb).mpr
    (integrableOn_mul_sum_Icc c (m := 0) (exp_pos _).le dh)
  have integral := weighted_band_integral hu1 huv (by positivity : 0 < C / u ^ A) S hi cost
  have abel := sum_mul_eq_sub_sub_integral_mul c (f := fun t => (log t)⁻¹) (exp_pos _).le hb
    (fun _ ht => (Real.differentiableAt_log ((exp_pos u).trans_le ht.1).ne').inv
      (log_pos (ha.trans_le ht.1)).ne') dh
  unfold S at start integral
  rw [← intervalIntegral.integral_of_le hb, start, mul_zero, sub_zero, log_exp] at abel
  have eq : (∑ p ∈ Ioc ⌊exp u⌋₊ ⌊exp v⌋₊ with Nat.Prime p, (ν p : ℝ) / p / log p) =
      ∑ p ∈ Ioc ⌊exp u⌋₊ ⌊exp v⌋₊, (log p)⁻¹ * c p := by
    rw [sum_filter]
    apply sum_congr rfl
    intro p hp
    by_cases hpr : p.Prime <;> simp [c, hpr, (mem_Ioc.mp hp).1, div_eq_inv_mul]
  have boundary : |v⁻¹ * S (exp v) - (log v - log u) / v| ≤ C / u ^ A := by
    have e := cost _ hb
    rw [log_exp] at e
    rw [div_eq_inv_mul, ← mul_sub, abs_mul, abs_of_nonneg (inv_nonneg.mpr (hu0.le.trans huv))]
    exact (mul_le_of_le_one_left (abs_nonneg _) (inv_le_one_of_one_le₀ (hu1.trans huv))).trans e
  unfold S at boundary
  rw [eq, abel, abs_le]
  simp only [div_eq_mul_inv] at boundary integral ⊢
  constructor <;> linarith only [abs_le.mp boundary, abs_le.mp integral]

theorem weighted_band_mass (ν : ℕ → ℕ) (B : ℕ) (hν : ∀ p : ℕ, p.Prime → ν p ≤ B)
    (h : BandQ1 ν) (A : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ᶠ u : ℝ in atTop, ∀ v : ℝ, u ≤ v →
      |(∑ p ∈ Nat.primesLE ⌊exp v⌋₊ with exp u ≤ (p : ℕ) ∧ (p : ℝ) < exp v,
        (ν p : ℝ) / p / log p) - (1 / u - 1 / v)| ≤ C / u ^ A := by
  obtain ⟨C, hc, estimate⟩ := weighted_band_mass_Ioc ν h A
  refine ⟨B + C, by positivity, ?_⟩
  filter_upwards [estimate, eventually_ge_atTop (1 : ℝ),
    (isLittleO_pow_exp_pos_mul_atTop A zero_lt_one).bound one_pos] with u hu hu1 hs v huv
  have hu0 := zero_lt_one.trans_le hu1
  simp only [one_mul, Real.norm_eq_abs, abs_of_pos (pow_pos hu0 A), abs_of_pos (exp_pos _)] at hs
  have edge := band_endpoint (fun p => (ν p : ℝ) / p / log p) B (exp_pos u) (exp_le_exp.mpr huv)
    (fun p hp ht => by
      have hl : 1 ≤ log p := hu1.trans ((le_log_iff_exp_le ((exp_pos u).trans_le ht)).mpr ht)
      exact ⟨div_nonneg (by positivity) (zero_le_one.trans hl), (div_le_self (by positivity) hl).trans
        ((div_le_div_of_nonneg_left (Nat.cast_nonneg _) (exp_pos u) ht).trans
          (div_le_div_of_nonneg_right (Nat.cast_le.mpr (hν p hp)) (exp_pos u).le))⟩)
  refine (abs_sub_le _ _ _).trans (le_trans (add_le_add edge (hu v huv)) ?_)
  rw [add_div]
  exact add_le_add (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (pow_pos hu0 _) hs) le_rfl

end RootSieve
