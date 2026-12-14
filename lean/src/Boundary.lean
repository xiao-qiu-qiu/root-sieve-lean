import BoundaryStep
import BottomDefect

namespace RootSieve.Signed
open Real Finset Filter Polynomial

theorem boundary {f : ℤ[X]} (hf : NoFixedPrime f)
    (q1 : BandQ1 (fun p => (rootsAt f p).card)) {a D : ℝ} (ha : 0 < a)
    (asym : ∀ t : ℝ, 1 ≤ t → |sqSum (ratio f) (exp t) - a * t| ≤ D) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ h : ℝ in atTop, ∀ (R : Table) (m : ℕ) (i : Bool) (v : ℝ),
      Full f R → RealFrame m h → bottom h ≤ v → v ≤ h →
      -(K * exp (-1.01 * max (h / v) 3)) ≤ defect profile a i R m h v := by
  obtain ⟨J, hj, near⟩ := near_bound hf ha asym
  obtain ⟨T, data⟩ := eventually_atTop.mp ((eventually_ge_atTop (16 : ℝ)).and
    ((bottom_grows.eventually_ge_atTop 2).and (near.and ((boundary_step hf q1).and
      ((bottom_defect hf q1 ha asym).and (transfer_error hf q1 1500))))))
  have t16 := (data T le_rfl).1
  let charge := J * (20 * exp (1.01 * 3))
  let K := max (1000 * (2 + charge)) ((2 + 2 * a) * (2 * T) ^ 2 * exp (1.01 * (2 * T)))
  have cp : 0 < charge := by unfold charge; positivity
  have hk : 1000 * (2 + charge) ≤ K := le_max_left _ _
  have kp : 0 < K := by linarith
  refine ⟨K, kp, ?_⟩
  filter_upwards [eventually_ge_atTop T] with h th R m i v full frame bv vh
  change -(K * rate h v) ≤ _
  generalize rank_eq : ⌊h⌋₊ = n
  induction n using Nat.strong_induction_on generalizing h R m i v with
  | ind n ih =>
    obtain ⟨h16, b2, close, step, far, err⟩ := data h th
    have hp : 0 < h := by linarith
    have v1 : 1 ≤ v := by linarith
    have vp := zero_lt_one.trans_le v1
    have rp : 0 < rate h v := exp_pos _
    by_cases short : h ≤ 2 * T
    · have raw := crude_defect ha hp v1 frame R i
      have upper : max (h / v) 3 ≤ 2 * T :=
        max_le ((div_le_self hp.le v1).trans short) (by linarith)
      have comp : (2 + 2*a) * h^2 * exp (1.01 * max (h/v) 3) ≤ K := by
        refine le_trans ?_ (le_max_right _ _)
        exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le short 2)
          (by positivity)) (exp_le_exp.mpr (by linarith only [upper])) (by positivity) (by positivity)
      rw [rate, neg_mul, exp_neg, ← div_eq_mul_inv]
      exact (abs_le.mp (raw.trans ((le_div_iff₀ (exp_pos _)).mpr comp))).1
    by_cases top : h ≤ 2 * v
    · have pay : J ≤ K * rate h v := by
        rw [rate, max_eq_right ((div_le_iff₀ vp).mpr (by linarith)), neg_mul, exp_neg,
          ← div_eq_mul_inv, le_div_iff₀ (exp_pos _)]
        unfold charge at hk
        linarith only [hk, mul_pos hj (exp_pos (1.01 * 3))]
      exact (neg_le_neg pay).trans (close R m i v full frame vp vh top)
    have v2 := (lt_of_not_ge top).le
    let d := fun (p : ℕ) (x : ZMod p) =>
      defect profile a (!i) (child R p x) (width m p x) (h - log p) (log p)
    have children := step R v K J d full bv v2 kp.le hj.le
    have row : -((0.999 * K + charge) * rate h v) ≤
        ∑ p ∈ band (bottom h) v, ∑ x ∈ R p, weight h p * d p x := by
      apply children
      intro p mem x _
      obtain ⟨prime, lo, hi⟩ := mem_band.mp mem
      have lp : 0 < log p := by linarith
      have high : T ≤ h - log p := by linarith
      have fits := (bottom_mono (t16.trans high) (sub_le_self _ lp.le)).trans lo
      have next : Full f (child R p x) := pull_full full _ _
      have subframe := frame.child prime x
      split
      · have smaller : ⌊h - log p⌋₊ < n := by
          rw [← rank_eq]
          have fl := Nat.floor_le (by linarith : 0 ≤ h - log p)
          exact_mod_cast (show (⌊h - log p⌋₊ : ℝ) < ⌊h⌋₊ by
            linarith only [fl, Nat.lt_floor_add_one h, b2, lo])
        exact ih _ smaller (h - log p) high _ _ _ _ next subframe fits (by linarith) rfl
      · rename_i small
        have low := (div_lt_iff₀ lp).mp (lt_of_not_ge small)
        exact (data _ high).2.2.1 _ _ _ _ next subframe lp (by linarith) low.le
    have tiny := rate_lower h16 bv vp
    have start := (abs_le.mp ((far R m i full frame).trans tiny)).1
    have remainder := (abs_le.mp ((err R i _ v full le_rfl bv v2).trans tiny)).1
    rw [transfer profile a i R m bv vh]
    change _ ≤ _ + (∑ p ∈ band (bottom h) v, ∑ x ∈ R p, weight h p * d p x) + _
    linarith only [start, row, remainder, mul_le_mul_of_nonneg_right hk rp.le]

end RootSieve.Signed
