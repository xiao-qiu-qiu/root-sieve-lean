import SquareCRT
import PanelCount
import PanelGeometry
import MarkedExtension

namespace RootSieve.Square
open Real Finset Polynomial
open Signed.Panel (labelled error)
open Jacobsthal.Signed.Boundary (mem_block)
open Jacobsthal.Denominator (gain)
noncomputable section

private theorem surplus_arithmetic {a W w H N e b : ℝ} (ha : 0 < a) (hw : 0 < w)
    (half : W/2 ≤ w) (whole : w ≤ W) (big : 2 ≤ log W)
    (hb : 0 ≤ b) (slack : 2*b ≤ log W)
    (lower : a*(log W/2 + 0.4*b) ≤ H) (upper : H ≤ a*(log W/2 + b))
    (he : 0 ≤ e) (err : 2*log w - a*log w ^ 2 / w * N ≤ e) :
    W*a*(0.2*b - 4*e) ≤ H^2 * N - w*H := by
  have hW := hw.trans_le whole
  have hi := log_le_log hw whole
  have lo : log W/2 ≤ log w := by
    have h := log_le_log (by positivity : 0 < W/2) half
    rw [log_div (by positivity) (by norm_num)] at h
    linarith [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have pos : 0 < log w := by linarith
  let r := H / (a * log w)
  have gap : 0.8 * a * b ≤ 2*H - a*log w := by
    linarith [mul_le_mul_of_nonneg_left hi ha.le]
  have rlo : 0.5 ≤ r := by
    apply (le_div_iff₀ (by positivity : 0 < a * log w)).mpr
    linarith [mul_nonneg ha.le hb]
  have rhi : r ≤ 2 := by
    apply (div_le_iff₀ (by positivity : 0 < a * log w)).mpr
    linarith [mul_le_mul_of_nonneg_left (show log W/2 + b ≤ 2 * log w by linarith) ha.le]
  have rsq : r^2 ≤ 4 := by nlinarith
  have bonus : 0.4*a*b ≤ r*(2*H - a*log w) := by
    linarith [mul_le_mul rlo gap (by positivity) (by linarith only [rlo])]
  have loss : r^2*a*(2*log w - a*log w ^ 2 / w * N) ≤ 4*a*e :=
    (mul_le_mul_of_nonneg_left err (by positivity)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right rsq ha.le) he)
  calc
    _ ≤ w*(0.4*a*b - 4*a*e) := by
      linarith only [mul_le_mul_of_nonneg_right half (by positivity : 0 ≤ a*b),
        mul_le_mul_of_nonneg_right whole (by positivity : 0 ≤ a*e)]
    _ ≤ w*(r*(2*H - a*log w) - r^2*a*(2*log w - a*log w ^ 2 / w * N)) :=
      mul_le_mul_of_nonneg_left (sub_le_sub bonus loss) hw.le
    _ = H^2 * N - w*H := by
      unfold r
      field_simp
      ring

variable {f : ℤ[X]} {R : Table} {a A ell B E : ℝ} {Y Q : ℕ} {S : Finset ℕ}

theorem signal_lower (hf : NoFixedPrime f) (ha : 0 < a) (full : Full f R)
    (ext : Marked.Extension f a A ell Y Q S) (hy : 0 < Y) (hq : 0 < Q)
    (big : 2 ≤ log Y - log Q) (slack : 2*gain ell ≤ log Y - log Q)
    {q : ℕ} (mem : q ∈ labelled R Q) (c : ZMod q) :
    ((Y : ℝ)/Q)*a*(0.2*gain ell - 4*error a R Y q c) ≤ signal f S R Y q c := by
  obtain ⟨lt, le, prime⟩ := mem_block.mp (mem_filter.mp mem).1
  refine le_trans ?_ (surplus_le hf ext.squarefree full Y q c
    (fun d hd => (ext.small d hd).trans lt))
  have qp : 0 < (q : ℝ) := by exact_mod_cast prime.pos
  have lower : ((Y : ℝ)/Q)/2 ≤ (Y : ℝ)/q := by
    rw [← div_mul_eq_div_div, mul_comm (Q : ℝ)]
    exact div_le_div_of_nonneg_left (by positivity) qp (by exact_mod_cast le)
  have upper : (Y : ℝ)/q ≤ (Y : ℝ)/Q :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) (by exact_mod_cast lt.le)
  have eq := log_div (by positivity : (Y : ℝ) ≠ 0) (by positivity : (Q : ℝ) ≠ 0)
  refine surplus_arithmetic ha (by positivity) lower upper (eq.symm ▸ big)
    (by unfold gain; positivity) (eq.symm ▸ slack) ?_ ?_ (le_max_left _ _) ?_
  · rw [eq]
    exact ext.lower
  · rw [eq]
    exact ext.upper
  · rw [fibre_card R Y prime c]
    unfold error Signed.count Signed.width Signed.child
    simp only [exp_log qp, Nat.ceil_natCast]
    exact le_max_right _ _

/-- The unnormalised form of Q12, with the energy budget of Q10 made explicit. -/
theorem q12 (hf : NoFixedPrime f) (ha : 0 < a) (full : Full f R)
    (ext : Marked.Extension f a A ell Y Q S) (hy : 0 < Y) (hq : 0 < Q)
    (big : 2 ≤ log Y - log Q) (slack : 2*gain ell ≤ log Y - log Q)
    (c : (q : ℕ) → ZMod q)
    (err : (∑ q ∈ labelled R Q, error a R Y q (c q)) ≤ B * ((labelled R Q).card : ℝ) * E)
    (low : B * E ≤ gain ell/40) :
    ((labelled R Q).card : ℝ) * ((Y : ℝ)/Q) * a * (gain ell/10) ≤
      ∑ q ∈ labelled R Q, signal f S R Y q (c q) := by
  refine le_trans ?_ (sum_le_sum fun q h => signal_lower hf ha full ext hy hq big slack h (c q))
  rw [← mul_sum, sum_sub_distrib, sum_const, nsmul_eq_mul, ← mul_sum]
  have budget := mul_le_mul_of_nonneg_right low (Nat.cast_nonneg (α := ℝ) (labelled R Q).card)
  calc
    _ = ((Y : ℝ)/Q)*a*(((labelled R Q).card : ℝ)*(gain ell/10)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith only [budget, err]) (by positivity)

end
end RootSieve.Square
