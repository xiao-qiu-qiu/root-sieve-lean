import SampleModel
import GroupCatalog

namespace RootSieve.Sample
open Finset Real Polynomial
open Jacobsthal.Cartesian Jacobsthal.Denominator Jacobsthal.Lists
open Jacobsthal.Square (size)
open scoped Classical

variable {f : ℤ[X]} {a A ell : ℝ} {Y Q : ℕ} {S : Finset ℕ}
  {T : Finset (Finset ℕ)} {s : Finset ℕ} {g : GroupKey (depth ell)}
  {draw : Draw (depth ell) (samples ell)}

private theorem length_le (Y d r : ℕ) (pos : 0 < d) :
    (length Y d r : ℝ) ≤ (Y : ℝ) / d + 1 := by
  have bound : length Y d r ≤ (Y+d)/d :=
    Nat.div_le_div_right (by omega)
  refine (Nat.cast_le.mpr bound).trans (Nat.cast_div_le.trans ?_)
  rw [Nat.cast_add, add_div, div_self (Nat.cast_pos.mpr pos).ne']

private theorem tuple_product (ext : Marked.Extension f a A ell Y Q S)
    (ok : Group.Eligible ell (log Y - log Q) Q T) (hs : s ∈ T) :
    (∏ i, (chooseTuple ell s i : ℝ)) ≤ exp (log Y / 100) := by
  have bound (i : Fin (depth ell)) :
      (chooseTuple ell s i : ℝ) ≤ exp (log Y / (100 * (depth ell : ℝ))) := by
    obtain ⟨prime, _, upper⟩ := ext.primes _ (ok.supplied hs i)
    exact (log_le_iff_le_exp (Nat.cast_pos.mpr prime.pos)).mp upper
  refine (prod_le_prod₀ (g := fun _ => exp (log Y / (100 * (depth ell : ℝ))))
    (fun _ _ => Nat.cast_nonneg _) (fun i _ => bound i)).trans_eq ?_
  rw [prod_const, card_univ, Fintype.card_fin, ← exp_nat_mul]
  have pos : 0 < (depth ell : ℝ) := Nat.cast_pos.mpr ext.slots
  congr 1
  field_simp

theorem short (ext : Marked.Extension f a A ell Y Q S)
    (ok : Group.Eligible ell (log Y - log Q) Q T)
    (lower : ∀ s ∈ T, exp (log Y - log Q - 2*A*ell) < size s)
    (listed : g ∈ T.image (key ell)) (yp : 0 < Y) (qp : 0 < Q)
    (low : 0.36 * log Y ≤ log Q) (high : ell ^ 2 ≤ log Q)
    (room : 100 * A * ell ≤ ell ^ 2) (r : ℕ) : length Y g.1 r ≤ Q ^ 2 := by
  obtain ⟨s, hs, rfl⟩ := mem_image.mp listed
  have yr : 0 < (Y : ℝ) := Nat.cast_pos.mpr yp
  have qr : 0 < (Q : ℝ) := Nat.cast_pos.mpr qp
  have core := Nat.pos_of_ne_zero (ok.core hs).1.ne_zero
  have pos : 0 < ((key ell s).1 : ℝ) := Nat.cast_pos.mpr core
  have above := lower s hs
  rw [← ok.original hs] at above
  have estimate := above.trans_le (mul_le_mul_of_nonneg_left (tuple_product ext ok hs) pos.le)
  have bound := log_lt_log (exp_pos _) estimate
  rw [log_exp, log_mul pos.ne' (exp_pos _).ne', log_exp] at bound
  have exactLength : (Y : ℝ) / (key ell s).1 < (Q : ℝ) ^ 2 := by
    rw [← log_lt_log_iff (div_pos yr pos) (by positivity),
      log_div yr.ne' pos.ne', log_pow, Nat.cast_ofNat]
    linarith only [low, high, room, bound, sq_nonneg ell]
  have rounded : (length Y (key ell s).1 r : ℝ) < (Q : ℝ) ^ 2 + 1 := by
    linarith only [length_le Y _ r core, exactLength]
  exact Nat.le_of_lt_succ (by exact_mod_cast rounded)

private theorem row_exponent (large : 100 ≤ ell) (tall : ∀ i, exp (4 * ell) ≤ draw.box i) :
    (∑ i, (samples ell : ℝ) / draw.box i) ≤ 1 := by
  have picks : (samples ell : ℝ) ≤ exp (0.01 * ell) := Nat.floor_le (exp_pos _).le
  have slots : (depth ell : ℝ) ≤ ell / 400 := Nat.floor_le (by linarith)
  calc
    _ ≤ ∑ _i : Fin (depth ell), exp (-ell) := by
      refine sum_le_sum fun i _ => ?_
      refine (div_le_div₀ (exp_pos _).le picks (exp_pos _) (tall i)).trans ?_
      rw [← exp_sub, exp_le_exp]
      linarith
    _ ≤ 1 := by
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, exp_neg,
        ← div_eq_mul_inv, div_le_iff₀ (exp_pos _), one_mul]
      linarith only [slots, large, add_one_le_exp ell]

theorem weighted_length (ok : Group.Eligible ell (log Y - log Q) Q T)
    (lower : ∀ s ∈ T, exp (log Y - log Q - 2*A*ell) < size s)
    (listed : g ∈ T.image (key ell)) (scales : draw.box = fun i => exp (base (g.2 i)))
    (yp : 0 < Y) (qp : 0 < Q) (ap : 0 < A) (large : 100 ≤ ell) (wide : gap ≤ ell) (r : ℕ) :
    (length Y g.1 r : ℝ) * draw.rowCost ≤ exp ((2*A + 100 + gap) * ell) * Q := by
  obtain ⟨s, hs, rfl⟩ := mem_image.mp listed
  have gp : 0 ≤ gap := by linarith only [gap_large]
  have ep : 0 ≤ ell := by linarith
  have qr : 0 < (Q : ℝ) := Nat.cast_pos.mpr qp
  have core := Nat.pos_of_ne_zero (ok.core hs).1.ne_zero
  have pos : 0 < ((key ell s).1 : ℝ) := Nat.cast_pos.mpr core
  have bounds (i : Fin (depth ell)) :
      exp (4 * ell) ≤ draw.box i ∧ (chooseTuple ell s i : ℝ) ≤ draw.box i * exp gap := by
    obtain ⟨prime, above, _⟩ := supply_mem (ok.supplied hs i)
    have below := (mem_bin.mp (assigned prime)).2.2
    rw [scales]
    change exp (4 * ell) ≤ exp (base (index (chooseTuple ell s i))) ∧
      (chooseTuple ell s i : ℝ) ≤ exp (base (index (chooseTuple ell s i))) * exp gap
    constructor
    · apply exp_le_exp.mpr
      nlinarith only [large, wide, above, below, mul_le_mul_of_nonneg_right large ep]
    · rw [← exp_add]
      exact (log_le_iff_le_exp (Nat.cast_pos.mpr prime.pos)).mp below
  let boxes := ∏ i, draw.box i
  have boxesLarge : 1 ≤ boxes := one_le_prod₀ fun i _ =>
    (one_le_exp_iff.mpr (by positivity : 0 ≤ 4 * ell)).trans (bounds i).1
  have boxesPos := zero_lt_one.trans_le boxesLarge
  have tupleSize : (∏ i, (chooseTuple ell s i : ℝ)) ≤ boxes * exp (ell * gap) := by
    refine (prod_le_prod₀ (fun i _ => Nat.cast_nonneg (chooseTuple ell s i))
      (fun i _ => (bounds i).2)).trans ?_
    rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, ← exp_nat_mul]
    have slots : (depth ell : ℝ) ≤ ell / 400 := Nat.floor_le (by positivity)
    have few : (depth ell : ℝ) ≤ ell := by linarith only [slots, ep]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right few gp)) boxesPos.le
  have retained : exp (log Y - log Q - 2*A*ell) ≤
      ((key ell s).1 : ℝ) * (boxes * exp (ell * gap)) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left tupleSize pos.le)
    rw [ok.original hs]
    exact (lower s hs).le
  rw [exp_sub, exp_sub, exp_log (Nat.cast_pos.mpr yp), exp_log qr,
    div_le_iff₀ (exp_pos _), div_le_iff₀ qr] at retained
  let scale := exp (2*A*ell + ell * gap) * Q
  have main : (Y : ℝ) / (key ell s).1 ≤ scale * boxes := by
    rw [div_le_iff₀ pos]
    refine retained.trans_eq ?_
    unfold scale
    rw [exp_add]
    ring
  have reserve : 1 ≤ scale * boxes := by
    have high : 1 ≤ exp (2*A*ell + ell * gap) := one_le_exp_iff.mpr (by positivity)
    exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le high (Nat.one_le_cast.mpr qp)) boxesLarge
  have len : (length Y (key ell s).1 r : ℝ) ≤ 2 * (scale * boxes) :=
    (length_le Y _ r core).trans (by linarith only [main, reserve])
  have overhead : 2 * exp 1 * exp (2*A*ell + ell * gap) ≤ exp ((2*A + 100 + gap) * ell) := by
    refine (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right exp_one_gt_two.le (exp_pos 1).le) (exp_pos _).le).trans ?_
    rw [← exp_add, ← exp_add, exp_le_exp]
    linarith only [large]
  have exponent := row_exponent (draw := draw) large (fun i => (bounds i).1)
  rw [Draw.rowCost, ← mul_div_assoc, div_le_iff₀ boxesPos]
  refine (mul_le_mul len (exp_le_exp.mpr exponent) (exp_pos _).le
    (by linarith only [reserve])).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right overhead qr.le) boxesPos.le)
  unfold scale
  exact le_of_eq (by ring)

end RootSieve.Sample
