import TransferError
import JacobsthalLinearSmooth

namespace RootSieve.Signed
open Finset Real
open Jacobsthal.Signed.Boundary
noncomputable section

def balance : Profile := Linear.balance

theorem balance_unit {s : ℝ} (hs : s ≤ 3) : balance true s = 1 :=
  Linear.unit s hs

theorem balance_smooth : ∃ K : ℝ, 0 < K ∧ Jacobsthal.Signed.Smooth Linear.profile balance K := by
  obtain ⟨C, hc, hd⟩ := Linear.factorial_decay
  exact ⟨12 * C, by linarith, Linear.smooth hc hd le_rfl⟩

theorem balance_decay : ∃ C : ℝ, 0 < C ∧ ∀ i : Bool, ∀ s : ℝ, 2 ≤ s →
    |balance i s| ≤ C * exp (-1.01 * s) := by
  obtain ⟨K, hk, smooth⟩ := balance_smooth
  exact ⟨K / 4, by positivity, smooth.tail⟩

/-- Scaling both inputs to the H2 difference gives a step of 1/T in the height. -/
def balanceDiff (T : ℝ) (i : Bool) (h v : ℝ) :=
  Jacobsthal.Signed.diff Linear.profile i (T * h) (T * v)

theorem balance_approx {K T h v : ℝ} (smooth : Jacobsthal.Signed.Smooth Linear.profile balance K)
    (hk : 0 < K) (ht : 1 ≤ T) (hh : 16 ≤ h) (hv : 1 ≤ v) (vh : v ≤ h)
    (i : Bool) (odd : i = false → 2 * v ≤ h) :
    |balanceDiff T i h v - balance i (h/v)| ≤ 10 * K / T := by
  have tp := zero_lt_one.trans_le ht
  have vp := zero_lt_one.trans_le hv
  have th := hh.trans (le_mul_of_one_le_left (vp.le.trans vh) ht)
  have m (hi : i = false) : 2 * (T * v) ≤ T * h := by
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (odd hi) tp.le
  have est := smooth.approx hk.le i th (mul_pos tp vp) (mul_le_mul_of_nonneg_left vh tp.le) m
  rw [mul_div_mul_left _ _ tp.ne'] at est
  exact est.trans (div_le_div_of_nonneg_left (by positivity) tp (le_mul_of_one_le_right tp.le hv))

private theorem diff_eq {T h v : ℝ} (ht : 0 < T) (hv : 0 < v) (vh : v ≤ h) (i : Bool) :
    balanceDiff T i h v = (T * h^2 / 2) * sign i *
      (model profile i h v / h^2 - model profile i (h + 1/T) v / (h + 1/T)^2) := by
  have hp := hv.trans_le vh
  have bigger := vh.trans (le_add_of_nonneg_right (by positivity : 0 ≤ 1 / T))
  rw [balanceDiff, Jacobsthal.Signed.diff,
    show T*h + 1 = T*(h + 1/T) by field_simp,
    mul_div_mul_left _ _ ht.ne', mul_div_mul_left _ _ ht.ne',
    Linear.profile, Linear.profile, max_eq_right ((one_le_div hv).mpr vh),
    max_eq_right ((one_le_div hv).mpr bigger)]
  unfold model profile Linear.scaled
  rw [show Jacobsthal.Signed.polarity i = sign i by cases i <;> rfl]
  field_simp

theorem balance_diff_transfer (R : Table) (i : Bool) {T h b v : ℝ}
    (ht : 0 < T) (hb : 0 < b) (bv : b ≤ v) (vh : 2*v ≤ h) :
    balanceDiff T i h v - (∑ p ∈ band b v, (R p).card *
      (weight h p * balanceDiff T (!i) (h - log p) (log p))) =
    balanceDiff T i h b + (T * h^2 / 2) *
      (mainError profile i R h b v / h^2 -
        mainError profile i R (h + 1/T) b v / (h + 1/T)^2) := by
  have vp := hb.trans_le bv
  have hp : 0 < h := by linarith
  have flip : sign (!i) = -sign i := by cases i <;> norm_num [sign]
  let row (t : ℝ) := ∑ p ∈ band b v, (R p).card *
    (weight t p * model profile (!i) (t - log p) (log p))
  have eq : (∑ p ∈ band b v, (R p).card * (weight h p *
      balanceDiff T (!i) (h - log p) (log p))) =
      -(T * h^2 / 2) * sign i * (row h / h^2 - row (h + 1/T) / (h + 1/T)^2) := by
    unfold row
    rw [sum_div, sum_div, ← sum_sub_distrib, mul_sum]
    apply sum_congr rfl
    intro p hm
    obtain ⟨prime, lo, hi⟩ := mem_band.mp hm
    have lp := hb.trans_le lo
    have gap : 0 < h - log p := by linarith
    have pp : 0 < (p : ℝ) := by exact_mod_cast prime.pos
    rw [diff_eq ht lp (by linarith), flip, weight, weight,
      show h + 1/T - log p = h - log p + 1/T by ring]
    field_simp
  rw [eq, diff_eq ht vp (by linarith), diff_eq ht hb (by linarith)]
  unfold mainError row
  ring

end
end RootSieve.Signed
