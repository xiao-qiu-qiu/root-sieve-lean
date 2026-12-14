import CostTerms

noncomputable section
namespace RootSieve.Square
open Real Finset Filter Polynomial
open Jacobsthal.Square (size load pool_load tail_split)
open Jacobsthal.Denominator (gain)
open Jacobsthal.Signed.Boundary (mem_block)
open Signed.Panel (labelled error)

variable {f : ℤ[X]} {R : Table} {S : Finset ℕ} {Y Q q : ℕ} {a ell : ℝ}

private def colourMean (R : Table) (Y q : ℕ) (c : ZMod q) (s : Finset ℕ) :=
  (∑ σ ∈ colours R s, discrepancy Y q c s σ) / ((colours R s).card : ℝ)

private theorem colourMean_mul (f : ℤ[X]) (S : Finset ℕ) (R : Table)
    (Y q : ℕ) (c : ZMod q) (s : Finset ℕ) :
    colourCoeff f R S s * colourMean R Y q c s =
      ∑ σ ∈ colours R s, lambda f S s * discrepancy Y q c s σ := by
  rw [colourCoeff, colourMean, ← mul_sum, mul_assoc]
  by_cases zero : (colours R s).card = 0
  · simp [card_eq_zero.mp zero]
  rw [mul_div_cancel₀ _ (by exact_mod_cast zero : ((colours R s).card : ℝ) ≠ 0)]

private theorem colourMean_bound (R : Table) (Y : ℕ) (c : ZMod q)
    (mem : q ∈ labelled R Q) (small : ∀ d ∈ S, d < Q)
    {s : Finset ℕ} (hs : s ∈ support S) : |colourMean R Y q c s| ≤ 1 := by
  obtain ⟨lt, _, prime⟩ := mem_block.mp (mem_filter.mp mem).1
  have inside := mem_powerset.mp hs
  have fresh : q ∉ s := fun hq => lt.asymm (pool_lt small (inside hq))
  by_cases zero : (colours R s).card = 0
  · simp [colourMean, zero]
  rw [colourMean, abs_div, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (colours R s).card),
    div_le_iff₀ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero zero)), one_mul]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simpa using sum_le_sum (s := colours R s) (fun σ _ =>
    discrepancy_bound Y prime c (fun _ hp => pool_prime (inside hp)) fresh σ)

theorem signal_truncate (hf : NoFixedPrime f) (full : Full f R)
    (ext : Marked.Extension f a (cutCost f) ell Y Q S)
    (pos : 0 ≤ ell) (light : load S ≤ 2*ell) (big : 400000000 * (momentCost f 22 + 1) ≤ ell)
    (mem : q ∈ labelled R Q) (c : ZMod q) :
    signal f S R Y q c ≤
      (∑ s ∈ bigTerms f ell Y Q S, ∑ σ ∈ colours R s, lambda f S s * discrepancy Y q c s σ) +
        2 * exp (log Y - log Q - ell) := by
  have est := tail_split (activeTerms f S) size (colourCoeff f R S) (colourMean R Y q c)
    (exp_pos (gain ell / 20))
    (fun _ hs => colourMean_bound R Y c mem ext.small (mem_filter.mp hs).1)
    (short_moment hf full ext pos light) (heavy_moment hf full ext pos light big)
  rw [bigTerms_eq full]
  simp only [colourMean_mul] at est
  refine le_trans (le_of_eq ?_) est
  unfold signal activeTerms
  symm
  apply sum_filter_of_ne
  intro s _ nonzero zero
  exact nonzero (by simp [zero])

/-- Q12 after removing both short moduli and large coloured coefficients. -/
theorem truncate (hf : NoFixedPrime f) (ha : 0 < a) :
    ∀ᶠ ell : ℝ in atTop, ∀ {R : Table} {Y Q : ℕ} {S : Finset ℕ} {B E : ℝ},
      Full f R → Marked.Extension f a (cutCost f) ell Y Q S → 0 < Y → 0 < Q →
      2 ≤ log Y - log Q → 2*gain ell ≤ log Y - log Q → log Q ≤ exp ell →
      ∀ c : (q : ℕ) → ZMod q,
      (∑ q ∈ labelled R Q, error a R Y q (c q)) ≤ B * ((labelled R Q).card : ℝ) * E →
      B * E ≤ gain ell/40 →
      ((labelled R Q).card : ℝ) * ((Y : ℝ)/Q) ≤
        ∑ q ∈ labelled R Q, ∑ s ∈ bigTerms f ell Y Q S, ∑ σ ∈ colours R s,
          lambda f S s * discrepancy Y q (c q) s σ := by
  have sq : Tendsto (fun x : ℝ => x^2) atTop atTop := tendsto_pow_atTop (by decide)
  filter_upwards [eventually_ge_atTop (0 : ℝ),
    eventually_ge_atTop (400000000 * (momentCost f 22 + 1)),
    eventually_ge_atTop (Erdos970.Mertens.M + Jacobsthal.Mertens.constant),
    sq.eventually_ge_atTop (300000000 / a)]
    with ell pos big large tall R Y Q S B E full ext hy hq gap slack scale c err low
  have light : load S ≤ 2*ell := by
    have estimate := pool_load (chosen := S) (one_le_exp_iff.mpr pos) (by
      intro d hd
      have dp := Nat.pos_of_ne_zero (ext.squarefree d hd).ne_zero
      exact (log_le_log (Nat.cast_pos.mpr dp) (Nat.cast_le.mpr (ext.small d hd).le)).trans scale)
    rw [log_exp] at estimate
    linarith only [estimate, large]
  have loss : exp (log Y - log Q - ell) ≤ (Y : ℝ)/Q := by
    refine (exp_le_exp.mpr (sub_le_self (log Y - log Q) pos)).trans_eq ?_
    rw [exp_sub, exp_log (Nat.cast_pos.mpr hy), exp_log (Nat.cast_pos.mpr hq)]
  have budget : 3 ≤ a * (gain ell / 10) := by
    unfold gain
    change 300000000 / a ≤ ell^2 at tall
    linarith only [(div_le_iff₀ ha).mp tall]
  have lower := (q12 hf ha full ext hy hq gap slack c err low).trans
    (sum_le_sum fun q mem => signal_truncate hf full ext pos light big mem (c q))
  rw [sum_add_distrib, sum_const, nsmul_eq_mul] at lower
  have nonneg := Nat.cast_nonneg (α := ℝ) (labelled R Q).card
  linarith only [lower, mul_le_mul_of_nonneg_left loss nonneg,
    mul_le_mul_of_nonneg_left budget
      (mul_nonneg nonneg (by positivity : 0 ≤ (Y : ℝ)/Q))]

end RootSieve.Square
