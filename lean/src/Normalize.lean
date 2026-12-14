import RatioSquare
import RatioContinuity
import OrdinaryCorrection
import SquareEuler
import AbelLimit
import ZetaLimit

namespace RootSieve
open Finset Filter Real Polynomial
open scoped Topology

private theorem euler_split {w : ℕ → ℝ} (hw : ∀ p, 0 ≤ w p) {s : ℝ} (hs : 0 < s)
    (N : ℕ) :
    exp (∑ p ∈ Nat.primesBelow N,
        (log (1 + w p * exp (-s * log p)) - log (1 + ordinary p * exp (-s * log p)))) *
      exp (∑ p ∈ Nat.primesBelow N,
        log ((1 + ordinary p * exp (-s * log p)) * (1 - exp (-s * log p) / (p : ℝ)))) *
      (∏ p ∈ Nat.primesBelow N, (1 - exp (-s * log p) / (p : ℝ))⁻¹) =
      ∏ p ∈ Nat.primesBelow N, (1 + w p * exp (-s * log p)) := by
  rw [exp_sum, exp_sum, ← prod_mul_distrib, ← prod_mul_distrib]
  refine prod_congr rfl fun p hp => ?_
  have pp : (1 : ℝ) < p := by exact_mod_cast (Nat.prime_of_mem_primesBelow hp).one_lt
  have pl : exp (-s * log p) ≤ 1 :=
    exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs.le) (log_pos pp).le)
  have z : 0 < 1 - exp (-s * log p) / (p : ℝ) :=
    sub_pos.mpr ((div_lt_one (zero_lt_one.trans pp)).mpr (pl.trans_lt pp))
  have a : 0 < 1 + w p * exp (-s * log p) :=
    add_pos_of_pos_of_nonneg one_pos (mul_nonneg (hw p) (exp_pos _).le)
  have b : 0 < 1 + ordinary p * exp (-s * log p) :=
    add_pos_of_pos_of_nonneg one_pos (mul_nonneg (ordinary_nonneg p) (exp_pos _).le)
  rw [exp_sub, exp_log a, exp_log b, exp_log (mul_pos b z)]
  rw [mul_assoc, mul_inv_cancel_right₀ z.ne', div_mul_cancel₀ _ b.ne']

theorem normalization {f : ℤ[X]} (hf : NoFixedPrime f) {a D V : ℝ}
    (asym : ∀ t : ℝ, 1 ≤ t → |sqSum (ratio f) (exp t) - a * t| ≤ D)
    (hv : 0 < V)
    (hlim : ∀ N : ℕ, ∀ᶠ t : ℝ in atTop, |t * Signed.productBelow f t - V| ≤ 1 / t ^ N) :
    a * V = exp (-eulerMascheroniConstant) := by
  have hw := ratio_nonneg hf
  obtain ⟨F, hF, lF⟩ := ratio_continuity _ _ hw ordinary_nonneg (ratio_square hf)
    ordinary_square (mertens_ratio hf hv hlim)
  obtain ⟨G, hG, lG⟩ := ordinary_correction
  obtain ⟨Z, hZ, lZ⟩ := zeta_limit
  have prod := (lF.rexp.mul lG.rexp).mul lZ
  rw [exp_zero, mul_one, mul_one, exp_sub, exp_log hv] at prod
  apply (eq_div_iff hv.ne').mp
  refine tendsto_nhds_unique (sqDirichlet_limit hw asym) (prod.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with s hs
  change 0 < s at hs
  have sums := sqDirichlet_summable hw asym hs
  have eq : exp (F s) * exp (G s) * Z s = ∑' n, sqDirichletTerm (ratio f) s n := by
    refine tendsto_nhds_unique ?_ (square_euler _ s hw sums)
    exact (((hF s hs).rexp.mul (hG s hs).rexp).mul (hZ s hs)).congr'
      (Eventually.of_forall (euler_split hw hs))
  rw [← eq]
  ring

end RootSieve
