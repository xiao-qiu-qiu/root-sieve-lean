import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Analysis.Complex.Exponential

namespace RootSieve
open Finset Real
open scoped Classical

/- The following four truncation lemmas are adapted from
`problems/jacobsthal-h2/proof/JacobsthalBonferroni.lean`. -/
private theorem grouped (taken : Finset ℕ) (order : ℕ) :
    (∑ subset ∈ taken.powerset with subset.card < order, (-1 : ℝ) ^ subset.card) =
      ∑ degree ∈ range order, (-1 : ℝ) ^ degree * (taken.card.choose degree : ℝ) := by
  trans ∑ degree ∈ range order,
    ∑ subset ∈ taken.powerset with subset.card = degree, (-1 : ℝ) ^ subset.card
  · simpa only [mem_range] using (sum_fiberwise_eq_sum_filter taken.powerset (range order)
      Finset.card (fun subset => (-1 : ℝ) ^ subset.card)).symm
  · refine sum_congr rfl fun degree _ => ?_
    rw [← card_powersetCard, ← nsmul_eq_mul', ← sum_const]
    refine sum_congr powersetCard_eq_filter.symm fun subset member => ?_
    rw [(mem_powersetCard.mp member).2]

private theorem alternating_bound (amount : ℕ) {order : ℕ} (positive : 1 ≤ order) :
    |(∑ degree ∈ range order, (-1 : ℝ) ^ degree * (amount.choose degree : ℝ)) -
      (if amount = 0 then 1 else 0)| ≤ (amount.choose order : ℝ) := by
  cases order with
  | zero => omega
  | succ cutoff =>
    cases amount with
    | zero => simp [sum_range_succ']
    | succ count =>
      have alternating : (∑ degree ∈ range (cutoff + 1),
          (-1 : ℝ) ^ degree * ((count + 1).choose degree : ℝ)) =
          (-1 : ℝ) ^ cutoff * (count.choose cutoff : ℝ) := by
        exact_mod_cast (Int.alternating_sum_range_choose_eq_choose (n := count) (m := cutoff))
      rw [alternating, ite_eq_right (Nat.succ_ne_zero count), sub_zero, abs_mul, abs_pow,
        abs_neg, abs_one, one_pow, one_mul, Nat.abs_cast, Nat.choose_succ_succ, Nat.cast_add]
      exact le_add_of_nonneg_right (Nat.cast_nonneg _)

private theorem pointwise (primes : Finset ℕ) (hit : ℕ → Prop)
    {order : ℕ} (positive : 1 ≤ order) :
    |(∑ subset ∈ primes.powerset with subset.card < order,
        (-1 : ℝ) ^ subset.card * (if ∀ prime ∈ subset, hit prime then 1 else 0)) -
      (if ∀ prime ∈ primes, ¬hit prime then 1 else 0)| ≤
    ∑ subset ∈ primes.powersetCard order, if ∀ prime ∈ subset, hit prime then (1 : ℝ) else 0 := by
  let taken := primes.filter hit
  have lower : (primes.powerset.filter (fun subset => subset.card < order)).filter
      (fun subset => ∀ prime ∈ subset, hit prime) =
      taken.powerset.filter (fun subset => subset.card < order) := by
    ext subset
    simp only [taken, mem_filter, mem_powerset, subset_iff]
    grind
  have upper : (primes.powersetCard order).filter (fun subset => ∀ prime ∈ subset, hit prime) =
      taken.powersetCard order := by
    ext subset
    simp only [taken, mem_filter, mem_powersetCard, subset_iff]
    grind
  have no_hits : (∀ prime ∈ primes, ¬hit prime) ↔ taken.card = 0 := by
    rw [card_eq_zero, filter_eq_empty_iff]
  simp only [mul_ite, mul_one, mul_zero]
  rw [← sum_filter, lower, grouped, sum_boole, upper, card_powersetCard]
  simp only [no_hits]
  exact alternating_bound taken.card positive

private theorem truncation (primes points : Finset ℕ) (hits : ℕ → ℕ → Prop)
    {order : ℕ} (positive : 1 ≤ order) :
    |(∑ subset ∈ primes.powerset with subset.card < order,
        (-1 : ℝ) ^ subset.card *
          ((points.filter fun point => ∀ prime ∈ subset, hits prime point).card : ℝ)) -
      ((points.filter fun point => ∀ prime ∈ primes, ¬hits prime point).card : ℝ)| ≤
    ∑ subset ∈ primes.powersetCard order,
      ((points.filter fun point => ∀ prime ∈ subset, hits prime point).card : ℝ) := by
  simp only [← sum_boole, mul_sum]
  rw [sum_comm, ← sum_sub_distrib]
  conv_rhs => rw [sum_comm]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun point _ => ?_)
  exact pointwise primes (fun prime => hits prime point) positive

private theorem weighted_tail (P : Finset ℕ) (g : ℕ → ℝ) (j : ℕ)
    (hg : ∀ p ∈ P, 0 ≤ g p) :
    (∑ S ∈ P.powerset with ¬S.card < j, ∏ p ∈ S, g p) ≤
      (100 : ℝ)⁻¹ ^ j * exp (100 * ∑ p ∈ P, g p) := by
  rw [inv_pow, ← div_eq_inv_mul, le_div_iff₀ (by positivity), sum_mul]
  calc
    _ ≤ ∑ S ∈ P.powerset with ¬S.card < j, ∏ p ∈ S, (g p * 100) := by
      apply sum_le_sum
      intro S hS
      obtain ⟨hsub, hcard⟩ := mem_filter.mp hS
      rw [prod_mul_distrib, prod_const]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (le_of_not_gt hcard))
        (prod_nonneg fun p hp => hg p (mem_powerset.mp hsub hp))
    _ ≤ ∑ S ∈ P.powerset, ∏ p ∈ S, (g p * 100) := by
      refine sum_le_sum_of_subset_of_nonneg (filter_subset _ _) ?_
      intro S hS _
      exact prod_nonneg fun p hp => mul_nonneg (hg p (mem_powerset.mp hS hp)) (by norm_num)
    _ ≤ _ := by
      rw [← prod_one_add, mul_sum, exp_sum]
      apply prod_le_prod₀
      · exact fun p hp => by have := hg p hp; positivity
      · intro p _
        rw [mul_comm (g p), add_comm]
        exact add_one_le_exp _

/-- Finite Bonferroni discrepancy. `hits p i` means that condition p holds at i. -/
theorem bonferroni (P points : Finset ℕ) (hits : ℕ → ℕ → Prop) (g w : ℕ → ℝ)
    {j : ℕ} (hj : 1 ≤ j) (hg : ∀ p ∈ P, 0 ≤ g p ∧ g p ≤ 1) (_hw : ∀ p ∈ P, 0 ≤ w p)
    (hint : ∀ S ⊆ P, |((points.filter fun i => ∀ p ∈ S, hits p i).card : ℝ) -
      points.card * ∏ p ∈ S, g p| ≤ ∏ p ∈ S, w p) :
    |((points.filter fun i => ∀ p ∈ P, ¬hits p i).card : ℝ) -
      points.card * ∏ p ∈ P, (1 - g p)| ≤
    (∑ S ∈ P.powerset with S.card ≤ j, ∏ p ∈ S, w p) +
      2 * points.card * (100 : ℝ)⁻¹ ^ j * exp (100 * ∑ p ∈ P, g p) := by
  let A (S : Finset ℕ) : ℝ := (points.filter fun i => ∀ p ∈ S, hits p i).card
  let G (S : Finset ℕ) := ∏ p ∈ S, g p
  let W (S : Finset ℕ) := ∏ p ∈ S, w p
  let U := P.powerset.filter fun S => S.card < j
  let V := P.powerset.filter fun S => ¬S.card < j
  let T := (100 : ℝ)⁻¹ ^ j * exp (100 * ∑ p ∈ P, g p)
  let N : ℝ := points.card
  have hN : 0 ≤ N := Nat.cast_nonneg _
  have hG {S : Finset ℕ} (hS : S ∈ P.powerset) : 0 ≤ G S :=
    prod_nonneg fun p hp => (hg p (mem_powerset.mp hS hp)).1
  have htail : ∑ S ∈ V, G S ≤ T := weighted_tail P g j fun p hp => (hg p hp).1
  have horder : ∑ S ∈ P.powersetCard j, A S ≤ (∑ S ∈ P.powersetCard j, W S) + N * T := by
    have hsub : P.powersetCard j ⊆ V := by
      intro S hS
      obtain ⟨hsp, he⟩ := mem_powersetCard.mp hS
      exact mem_filter.mpr ⟨mem_powerset.mpr hsp, by omega⟩
    have hsum := sum_le_sum_of_subset_of_nonneg (f := G) hsub
      (fun _ hS _ => hG (mem_filter.mp hS).1)
    refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hsum.trans htail) hN))
    rw [mul_sum, ← sum_add_distrib]
    exact sum_le_sum fun S hS => sub_le_iff_le_add.mp
      (abs_le.mp (hint S (mem_powersetCard.mp hS).1)).2
  have hlow : |(∑ S ∈ U, (-1 : ℝ) ^ S.card * A S) -
      N * (∑ S ∈ U, (-1 : ℝ) ^ S.card * G S)| ≤ ∑ S ∈ U, W S := by
    rw [mul_sum, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun S hS => ?_)
    rw [mul_left_comm N, ← mul_sub, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    exact hint S (mem_powerset.mp (mem_filter.mp hS).1)
  have hmodel : |N * (∑ S ∈ U, (-1 : ℝ) ^ S.card * G S) -
      N * ∏ p ∈ P, (1 - g p)| ≤ N * T := by
    have hexp : (∏ p ∈ P, (1 - g p)) = (∑ S ∈ U, (-1 : ℝ) ^ S.card * G S) +
        ∑ S ∈ V, (-1 : ℝ) ^ S.card * G S := by
      unfold U V G
      rw [sum_filter_add_sum_filter_not]
      simp_rw [sub_eq_add_neg]
      rw [prod_one_add]
      exact sum_congr rfl fun S _ => by rw [prod_neg]
    rw [hexp, mul_add, sub_add_cancel_left, abs_neg, abs_mul, abs_of_nonneg hN]
    apply mul_le_mul_of_nonneg_left _ hN
    refine (abs_sum_le_sum_abs _ _).trans (le_trans (sum_le_sum ?_) htail)
    intro S hS
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (hG (mem_filter.mp hS).1)]
  have hsplit : (∑ S ∈ P.powerset with S.card ≤ j, W S) =
      (∑ S ∈ U, W S) + ∑ S ∈ P.powersetCard j, W S := by
    rw [← sum_filter_add_sum_filter_not _ (fun S => S.card < j), powersetCard_eq_filter]
    apply congrArg₂ (· + ·) <;> apply sum_congr _ (fun _ _ => rfl) <;> ext S <;>
      simp only [U, mem_filter] <;> grind
  have hc := (truncation P points hits hj).trans horder
  rw [abs_sub_comm] at hc
  have hd := (abs_sub_le _ _ _).trans (add_le_add hc hlow)
  refine ((abs_sub_le _ _ _).trans (add_le_add hd hmodel)).trans ?_
  change _ ≤ (∑ S ∈ P.powerset with S.card ≤ j, W S) + 2 * N * _ * _
  rw [hsplit]
  unfold T
  exact le_of_eq (by ring)

end RootSieve
