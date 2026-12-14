import SignedTransfer
import AnalyticNumberTheory.SieveMethods.LinearSieveTransition

namespace RootSieve.Signed
open Real Finset MeasureTheory AnalyticNumberTheory.SieveMethods
noncomputable section

def profile (i : Bool) (s : ℝ) :=
  s * (exp (-eulerMascheroniConstant) * linearSieveProfile i s)

def atom (R : Table) (p : ℕ) : ℝ := (R p).card / (p : ℝ) / log p

theorem profile_quadrature (R : Table) (i : Bool) {h u v E : ℝ} (hu : 0 < u)
    (uv : u ≤ v) (vh : 2 * v ≤ h) (he : 0 ≤ E)
    (disc : ∀ y ∈ Set.Icc u v, |(∑ p ∈ band y v, atom R p) - (1/y - 1/v)| ≤ E) :
    |(∑ p ∈ band u v, atom R p * linearSieveProfile (!i) (h / log p - 1)) -
      1/h * (h/u * linearSieveProfile i (h/u) - h/v * linearSieveProfile i (h/v))| ≤
      2 * E * (2 * exp eulerMascheroniConstant) := by
  let x (p : ℕ) := h / log p
  have vp := hu.trans_le uv
  have hp : 0 < h := by linarith
  have hx (p : ℕ) (pIn : p ∈ band u v) : x p ∈ Set.Icc (h/v) (h/u) := by
    obtain ⟨_, lo, hi⟩ := mem_band.mp pIn
    exact ⟨div_le_div_of_nonneg_left hp.le (hu.trans_le lo) hi.le,
      div_le_div_of_nonneg_left hp.le hu lo⟩
  have cum (t : ℝ) (ht : t ∈ Set.Icc (h/v) (h/u)) :
      |(∑ p ∈ (band u v).filter (fun p => x p ≤ t), atom R p) - 1/h * (t - h/v)| ≤ E := by
    have tp := (div_pos hp vp).trans_le ht.1
    have y : h/t ∈ Set.Icc u v := by
      rw [Set.mem_Icc, le_div_iff₀ tp, div_le_iff₀ tp]
      constructor <;> linarith [(le_div_iff₀ hu).mp ht.2, (div_le_iff₀ vp).mp ht.1]
    have eq : (band u v).filter (fun p => x p ≤ t) = band (h/t) v := by
      ext p
      simp only [mem_filter, mem_band]
      constructor
      · rintro ⟨⟨prime, lo, hi⟩, le⟩
        refine ⟨prime, (div_le_iff₀ tp).mpr ?_, hi⟩
        rw [mul_comm]
        exact (div_le_iff₀ (hu.trans_le lo)).mp le
      · rintro ⟨prime, lo, hi⟩
        refine ⟨⟨prime, y.1.trans lo, hi⟩, (div_le_iff₀ (hu.trans_le (y.1.trans lo))).mpr ?_⟩
        rw [mul_comm]
        exact (div_le_iff₀ tp).mp lo
    rw [eq, show 1/h * (t-h/v) = 1/(h/t)-1/v by field_simp]
    exact disc _ y
  let F := fun s : ℝ => linearSieveProfile (!i) (s - 1)
  have mono : MonotoneOn F (Set.Icc (h/v) (h/u)) ∨ AntitoneOn F (Set.Icc (h/v) (h/u)) := by
    have mon := linearSieveProfile_mono (!i)
    cases i
    · exact Or.inr (fun _ _ _ _ le => mon (sub_le_sub_right le 1))
    · exact Or.inl (fun _ _ _ _ le => mon (sub_le_sub_right le 1))
  have q := finite_monotone_quadrature (band u v) x (atom R) (c := 1/h)
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) he) (by positivity : 0 ≤ 2 * exp eulerMascheroniConstant)
    (fun p hmem => div_nonneg (by positivity) (hu.le.trans (mem_band.mp hmem).2.1)) hx F
    ((continuous_linearSieveProfile _).comp (continuous_id.sub continuous_const))
    (fun _ _ => linearSieveProfile_bounds _ _) mono
    (fun _ _ hl hlr hr => finite_interval_discrepancy_of_cumulative _ _ _ he
      (fun p hmem => (hx p hmem).1) cum hl hlr hr)
  have order := div_le_div_of_nonneg_left hp.le hu uv
  have start : (if i then (1 : ℝ) else 2) ≤ h/v := by
    rw [le_div_iff₀ vp]
    split <;> linarith
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le order,
    show (∫ s in h/v..h/u, F s) = _ from linearSieveProfile_integral_from i start order] at q
  exact q

theorem main_error_le (R : Table) (i : Bool) {h u v E : ℝ} (hu : 0 < u)
    (uv : u ≤ v) (vh : 2 * v ≤ h) (he : 0 ≤ E)
    (disc : ∀ y ∈ Set.Icc u v, |(∑ p ∈ band y v, atom R p) - (1/y - 1/v)| ≤ E) :
    |mainError profile i R h u v| ≤ 4 * h ^ 2 * E := by
  have hp : 0 < h := by linarith
  let c := exp (-eulerMascheroniConstant)
  have cp : 0 < c := exp_pos _
  have eq : (∑ p ∈ band u v, (R p).card * (weight h p *
      model profile (!i) (h - log p) (log p))) = h^2 * c *
      ∑ p ∈ band u v, atom R p * linearSieveProfile (!i) (h / log p - 1) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro p hmem
    obtain ⟨prime, lo, hi⟩ := mem_band.mp hmem
    have pp : 0 < (p : ℝ) := by exact_mod_cast prime.pos
    have lp := hu.trans_le lo
    have gap : 0 < h - log p := by linarith
    rw [weight, model, profile, atom, sub_div, div_self lp.ne']
    unfold c
    field_simp
  have q := mul_le_mul_of_nonneg_left (profile_quadrature R i hu uv vh he disc)
    (mul_pos (sq_pos_of_pos hp) cp).le
  rw [← abs_of_pos (mul_pos (sq_pos_of_pos hp) cp), ← abs_mul,
    abs_of_pos (mul_pos (sq_pos_of_pos hp) cp)] at q
  have unit : |sign i| = 1 := by cases i <;> norm_num [sign]
  rw [mainError, eq, abs_mul, unit, one_mul]
  have norm : c * exp eulerMascheroniConstant = 1 := by
    unfold c
    rw [← exp_add, neg_add_cancel, exp_zero]
  have rhs : h^2 * c * (2 * E * (2 * exp eulerMascheroniConstant)) = 4 * h^2 * E := by
    linear_combination 4 * h^2 * E * norm
  refine le_trans (le_of_eq ?_) (q.trans_eq rhs)
  congr 1
  unfold model profile c
  field_simp
  ring

end
end RootSieve.Signed
