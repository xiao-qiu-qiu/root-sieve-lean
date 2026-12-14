import SquareMarked
import JacobsthalCatalogBound
import JacobsthalGroupChoice

namespace RootSieve.Group
open Finset Real Filter
open Jacobsthal.Cartesian Jacobsthal.Denominator
open Jacobsthal.Square (size modulus size_prod)
open scoped Topology Classical
noncomputable section

structure Eligible (ell H : ℝ) (Q : ℕ) (T : Finset (Finset ℕ)) : Prop where
  primes : ∀ s ∈ T, ∀ p ∈ s, Nat.Prime p ∧ p < Q
  marked : ∀ s ∈ T, depth ell ≤ (s ∩ supply ell).card
  upper : ∀ s ∈ T, size s ≤ exp (H + gain ell)

variable {T : Finset (Finset ℕ)} {s : Finset ℕ} {ell H : ℝ} {Q : ℕ}

namespace Eligible
variable (ok : Eligible ell H Q T)
include ok

theorem supplied (hs : s ∈ T) (i : Fin (depth ell)) : chooseTuple ell s i ∈ supply ell :=
  (mem_inter.mp ((Square.tuple_spec (ok.marked s hs)).2 (mem_image_of_mem _ (mem_univ i)))).2

theorem fits (hs : s ∈ T) : chooseTuple ell s ∈ options (key ell s) :=
  mem_arrangements.mpr ⟨fun i => assigned (supply_mem (ok.supplied hs i)).1,
    (Square.tuple_spec (ok.marked s hs)).1⟩

theorem core (hs : s ∈ T) :
    Squarefree (key ell s).1 ∧ (key ell s).1.primeFactors = s \ factors (chooseTuple ell s) := by
  have eq : (key ell s).1.primeFactors = s \ factors (chooseTuple ell s) :=
    Nat.primeFactors_prod fun p hp => (ok.primes s hs p (mem_sdiff.mp hp).1).1
  have free := Nat.squarefree_prod_primeFactors (key ell s).1
  rw [eq] at free
  exact ⟨free, eq⟩

theorem unpack (hs : s ∈ T) :
    (key ell s).1.primeFactors ∪ factors (chooseTuple ell s) = s := by
  rw [(ok.core hs).2, sdiff_union_of_subset
    ((Square.tuple_spec (ok.marked s hs)).2.trans inter_subset_left)]

theorem unique (left : Finset ℕ) (hl : left ∈ T) (right : Finset ℕ) (hr : right ∈ T)
    (same : key ell left = key ell right) (matchTuple : chooseTuple ell left = chooseTuple ell right) :
    left = right := by
  have eq := ok.unpack hl
  rw [same, matchTuple, ok.unpack hr] at eq
  exact eq.symm

theorem original (hs : s ∈ T) :
    ((key ell s).1 : ℝ) * (∏ i, (chooseTuple ell s i : ℝ)) = size s := by
  obtain ⟨inj, inside⟩ := Square.tuple_spec (ok.marked s hs)
  rw [size_prod, ← prod_sdiff (inside.trans inter_subset_left), factors, prod_image inj.injOn]
  change (modulus _ : ℝ) * _ = _
  rw [modulus, Nat.cast_prod]
  rfl

private theorem replacement (hs : s ∈ T) {t : Fin (depth ell) → ℕ}
    (ht : t ∈ options (key ell s)) :
    0 < (key ell s).1 ∧ (∀ i, t i ∈ reservoir ell) ∧
      ((key ell s).1 : ℝ) * (∏ i, (t i : ℝ)) ≤ exp (H + gain ell + (depth ell : ℝ) * gap) := by
  have bounds (i : Fin (depth ell)) :
      Nat.Prime (t i) ∧ log (t i) ≤ log (chooseTuple ell s i) + gap := by
    obtain ⟨prime, _, high⟩ := mem_bin.mp ((mem_arrangements.mp ht).1 i)
    have origin := (mem_arrangements.mp (ok.fits hs)).1 i
    exact ⟨prime, high.trans (add_le_add_left (mem_bin.mp origin).2.1.le _)⟩
  refine ⟨Nat.pos_of_ne_zero (ok.core hs).1.ne_zero, ?_, ?_⟩
  · intro i
    exact Jacobsthal.Mertens.through_mem.mpr ⟨(bounds i).1, (bounds i).2.trans
      (add_le_add_left (supply_mem (ok.supplied hs i)).2.2 _)⟩
  have compare (i : Fin (depth ell)) : (t i : ℝ) ≤ chooseTuple ell s i * exp gap := by
    have pos := Nat.cast_pos (α := ℝ) |>.mpr (supply_mem (ok.supplied hs i)).1.pos
    have high := exp_le_exp.mpr (bounds i).2
    rw [exp_add, exp_log pos, exp_log (Nat.cast_pos.mpr (bounds i).1.pos)] at high
    exact high
  refine (mul_le_mul_of_nonneg_left (prod_le_prod₀ (fun i _ => Nat.cast_nonneg (t i))
    (fun i _ => compare i)) (Nat.cast_nonneg _)).trans ?_
  rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, ← mul_assoc,
    ok.original hs, ← exp_nat_mul, exp_add]
  exact mul_le_mul_of_nonneg_right (ok.upper s hs) (exp_pos _).le

theorem catalog :
    (∑ g ∈ T.image (key ell), ((options g).card : ℝ)) ≤
      exp (H + gain ell + (depth ell : ℝ) * gap) *
        (∑ p ∈ reservoir ell, (p : ℝ)⁻¹) ^ depth ell := by
  let groups := T.image (key ell)
  let all := groups.sigma options
  let pack := fun item : Σ _g : GroupKey (depth ell), (Fin (depth ell) → ℕ) =>
    (item.1.1, item.2)
  have inj : Set.InjOn pack ↑all := by
    rintro ⟨first, left⟩ firstMem ⟨second, right⟩ secondMem same
    change (first.1, left) = (second.1, right) at same
    obtain ⟨head, rfl⟩ := Prod.mk.inj same
    have one : levels left = first.2 := option_level (mem_sigma.mp firstMem).2
    have two : levels left = second.2 := option_level (mem_sigma.mp secondMem).2
    have equal := Prod.ext head (one.symm.trans two)
    subst second
    rfl
  rw [← Nat.cast_sum, ← card_sigma, ← card_image_of_injOn inj]
  refine tuple_cost _ _ (exp_pos _) ?_ (fun _ h => (Jacobsthal.Mertens.through_mem.mp h).1.pos)
  intro item present
  obtain ⟨⟨g, t⟩, source, rfl⟩ := mem_image.mp present
  obtain ⟨groupIn, ht⟩ := mem_sigma.mp source
  change g ∈ groups at groupIn
  obtain ⟨part, hs, rfl⟩ := mem_image.mp groupIn
  exact ok.replacement hs ht

end Eligible

theorem q13 : ∀ᶠ ell : ℝ in atTop, ∀ (H : ℝ) (Q : ℕ) (T : Finset (Finset ℕ)),
    Eligible ell H Q T →
    (∑ g ∈ T.image (key ell), ((options g).card : ℝ)) ≤ exp (H + 1.01 * gain ell) := by
  have slow : Tendsto (fun x : ℝ => log x / x) atTop (𝓝 0) := by
    simpa using (isLittleO_pow_log_id_atTop (n := 1)).tendsto_div_nhds_zero
  filter_upwards [reservoir_bound, eventually_ge_atTop (100 : ℝ), eventually_ge_atTop (10000000 * gap),
    slow.eventually_le_const (by norm_num : (0 : ℝ) < 0.0000001)]
    with x light large wide tiny h q t ok
  have pos : 0 < x := by linarith
  have depthBound : (depth x : ℝ) ≤ x / 400 := Nat.floor_le (by positivity)
  have overhead : (depth x : ℝ) * (gap + log x) ≤ 0.01 * gain x := by
    have short := (div_le_iff₀ pos).mp tiny
    refine (mul_le_mul_of_nonneg_left (by linarith :
      gap + log x ≤ 0.0000004 * x) (Nat.cast_nonneg (depth x))).trans ?_
    unfold gain
    nlinarith only [mul_le_mul_of_nonneg_right depthBound pos.le]
  refine ok.catalog.trans ?_
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sum_nonneg fun _ _ => by positivity)
    light (depth x)) (exp_pos _).le).trans ?_
  rw [← exp_log pos, ← exp_nat_mul, ← exp_add, exp_le_exp]
  simp only [exp_log pos]
  linarith only [overhead]

end
end RootSieve.Group
