import PanelDyadic

noncomputable section
namespace RootSieve.Signed.Panel
open Real Filter Polynomial Finset Node
open scoped Classical

def allErrors (a : ℝ) (A : Table) (Y q : ℕ) := ∑ y ∈ A q, error a A Y q y

def inner (a : ℝ) (A : Table) (Y : ℕ) :=
  ∑ q ∈ second Y, 1 / (q : ℝ) * allErrors a A Y q

private theorem inner_bound {a : ℝ} (ha : 0 < a) (R : Table) {X : ℕ} (big : 2000 ≤ log X) :
    (∑ p ∈ first X, 1 / (p : ℝ) * ∑ x ∈ R p, inner a (child R p x) (length X p)) ≤
      total X (0.24 * log X) (root X R) (pay a) := by
  have bp : 0 < 0.24 * log X := by linarith
  have sub : first X ⊆ band (0.24 * log X) (log X / 3) := by
    intro p hp
    obtain ⟨prime, lo, hi⟩ := mem_band.mp hp
    exact mem_band.mpr ⟨prime, by linarith, by linarith⟩
  refine le_trans ?_ (two_extract R X bp (first X) (fun p => second (length X p)) sub
    (fun _ hp _ hq => (placement big hp hq).1) (fun _ hp _ hq => (placement big hp hq).2)
    (pay a) (pay_pos ha))
  simp only [inner, allErrors, mul_sum]
  refine sum_le_sum fun p hp => sum_le_sum fun x _ => sum_le_sum fun q hq =>
    sum_le_sum fun y _ => ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_left (error_le ha R big hp hq x y) (by positivity)

private theorem select_first {f : ℤ[X]} (hf : NoFixedPrime f)
    (q1 : BandQ1 (fun p => (rootsAt f p).card)) {a K D : ℝ} (ha : 0 < a) (hk : 0 < K)
    (asym : ∀ t : ℝ, 1 ≤ t → |sqSum (ratio f) (exp t) - a * t| ≤ D)
    (pos : ∀ᶠ X : ℕ in atTop, ∀ R : Table, Full f R → 1 ≤ energy a K R X) :
    ∃ H : ℝ, 0 < H ∧ ∀ᶠ X : ℕ in atTop, ∀ R : Table, Full f R →
      ∃ p ∈ first X, ∃ x ∈ R p, inner a (child R p x) (length X p) ≤ H * energy a K R X := by
  obtain ⟨C, hc, bound⟩ := pay_bound hf q1 ha hk asym pos
  obtain ⟨m, hm, lower⟩ := labelled_band hf q1 (by norm_num : (0 : ℝ) < 0.27)
    (by norm_num : (0.27 : ℝ) < 0.28)
  have grow : Tendsto (fun X : ℕ => log X) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine ⟨C / m, by positivity, ?_⟩
  filter_upwards [grow.eventually lower, grow.eventually_ge_atTop 2000, bound, pos]
    with X mass big hx hx' R full
  let P := (first X).filter fun p => 1 ≤ (rootsAt f p).card
  let price := C / m * energy a K R X
  have ep := zero_lt_one.trans_le (hx' R full)
  have pricep : 0 ≤ price := by unfold price; positivity
  have nn (p : ℕ) (x : ZMod p) : 0 ≤ inner a (child R p x) (length X p) :=
    sum_nonneg fun _ _ => mul_nonneg (by positivity) (sum_nonneg fun _ _ => le_max_left _ _)
  change m ≤ ∑ p ∈ P, 1 / (p : ℝ) at mass
  have ne : P.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h, sum_empty] at mass
    exact hm.not_ge mass
  have est : (∑ p ∈ P, 1 / (p : ℝ) * ∑ x ∈ R p, inner a (child R p x) (length X p)) ≤
      ∑ p ∈ P, 1 / (p : ℝ) * price := by
    rw [← sum_mul]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right mass pricep)
    refine le_trans ?_ ((inner_bound ha R big).trans ((hx R full).trans_eq ?_))
    · exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        fun p _ _ => mul_nonneg (by positivity) (sum_nonneg fun x _ => nn p x)
    · unfold price
      rw [← mul_assoc, mul_div_cancel₀ _ hm.ne']
  obtain ⟨p, pm, cheap⟩ := exists_le_of_sum_le ne est
  obtain ⟨hp, count⟩ := mem_filter.mp pm
  have prime := (mem_band.mp hp).1
  have pp : 0 < (p : ℝ) := by exact_mod_cast prime.pos
  rw [← full p prime] at count
  obtain ⟨x, hx⟩ := card_pos.mp count
  exact ⟨p, hp, x, hx, (single_le_sum (fun y _ => nn p y) hx).trans
    (le_of_mul_le_mul_left cheap (by positivity : 0 < 1 / (p : ℝ)))⟩

theorem q10 {f : ℤ[X]} (hf : NoFixedPrime f)
    (q1 : BandQ1 (fun p => (rootsAt f p).card)) {a K D : ℝ} (ha : 0 < a) (hk : 0 < K)
    (asym : ∀ t : ℝ, 1 ≤ t → |sqSum (ratio f) (exp t) - a * t| ≤ D)
    (pos : ∀ᶠ X : ℕ in atTop, ∀ R : Table, Full f R → 1 ≤ energy a K R X) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ X : ℕ in atTop, ∀ R : Table, Full f R → Choice a K B X R := by
  obtain ⟨H, hh, chooseFirst⟩ := select_first hf q1 ha hk asym pos
  obtain ⟨m, hm, lower⟩ := labelled_band hf q1 (by norm_num : (0 : ℝ) < 0.361)
    (by norm_num : (0.361 : ℝ) < 0.364)
  obtain ⟨J, hj, count⟩ := labelled_count hf q1
  obtain ⟨T, hT⟩ := eventually_atTop.mp lower
  obtain ⟨N, hN⟩ := eventually_atTop.mp count
  have grow : Tendsto (fun X : ℕ => log X) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  let B := J + 2 * H / m
  have bp : 0 < B := by unfold B; positivity
  refine ⟨B, bp, ?_⟩
  filter_upwards [chooseFirst, pos, grow.eventually_ge_atTop 2000, grow.eventually_ge_atTop (2*T),
    grow.eventually_ge_atTop (5 * N)] with X chooseX posX big high late R full
  obtain ⟨p, hp, x, hx, cheap⟩ := chooseX R full
  let A := child R p x
  let Y := length X p
  have fa : Full f A := pull_full full _ _
  have wide : 0.7 * log X ≤ log Y := (height big hp).2.2
  have low : m ≤ ∑ q ∈ (band (0.361 * log Y) (0.364 * log Y)).filter
      (fun q => 1 ≤ (A q).card), 1 / (q : ℝ) := by
    have eq : (band (0.361 * log Y) (0.364 * log Y)).filter (fun q => 1 ≤ (A q).card) =
        (band (0.361 * log Y) (0.364 * log Y)).filter (fun q => 1 ≤ (rootsAt f q).card) :=
      filter_congr fun q hq => by rw [fa q (mem_band.mp hq).1]
    rw [eq]
    exact hT _ (by linarith only [wide, high, big])
  obtain ⟨Q, lo, hi, average⟩ := pick (by linarith only [wide, big] : 1000 ≤ log Y) A
    (allErrors a A Y) (fun _ => sum_nonneg fun _ _ => le_max_left _ _) hm low cheap
  have lp : 0 < log Q := by linarith only [lo, wide, big]
  have large : N ≤ Q := by
    have qp := zero_lt_one.trans ((log_pos_iff (Nat.cast_nonneg Q)).mp lp)
    exact Nat.cast_le.mp (show (N : ℝ) ≤ Q by
      linarith only [log_le_sub_one_of_pos qp, lo, wide, late, big])
  have choices (q : ℕ) : ∃ c : ZMod q, q ∈ labelled A Q → c ∈ A q := by
    by_cases h : q ∈ labelled A Q
    · obtain ⟨y, hy⟩ := card_pos.mp (mem_filter.mp h).2
      exact ⟨y, fun _ => hy⟩
    · exact ⟨0, fun mem => (h mem).elim⟩
  choose c hc using choices
  refine ⟨p, hp, x, hx, Q, c, lo, hi, ?_, hc, ?_⟩
  · refine le_trans ?_ (hN Q large A fa)
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) lp.le)
  · refine le_trans ?_ (average.trans ?_)
    · exact sum_le_sum fun q hq =>
        single_le_sum (f := error a A Y q) (fun _ _ => le_max_left _ _) (hc q hq)
    · have ep := zero_lt_one.trans_le (posX R full)
      change (labelled A Q).card * (2 * (H * energy a K R X / m)) ≤
        B * (labelled A Q).card * energy a K R X
      rw [mul_comm B, mul_assoc, show 2 * (H * energy a K R X / m) =
        (2 * H / m) * energy a K R X by ring]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hj.le) ep.le) (Nat.cast_nonneg _)

end RootSieve.Signed.Panel
