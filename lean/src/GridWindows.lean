import GridBudget
import Capture
import RunOffsets

open Finset Real Filter
open scoped Classical
noncomputable section
namespace RootSieve.Signed.Window
open Jacobsthal.Grid

def place (t : Window) : Point := (t.d, t.r)

variable {f : Polynomial ℤ} {X : ℕ} {t : Window} {V : ℝ}

theorem Terminal.fits (tt : Terminal f (terminalScale X) V X t) (one : 1 ≤ V)
    (big : 1000 ≤ log X) (tiny : terminalScale X ≤ 0.001 * log X) :
    t.d ≤ X ∧ exp (0.9 * log X) ≤ t.d := by
  have dp : 0 < (t.d : ℝ) := Nat.cast_pos.mpr ((Nat.zero_le _).trans_lt tt.reduced)
  have xp := zero_lt_one.trans ((log_pos_iff (Nat.cast_nonneg X)).mp (by linarith only [big]))
  have tp := (log_pos_iff (Nat.cast_nonneg t.X)).mp (zero_lt_one.trans_le (one.trans tt.lower))
  have div := tt.width
  have top : (t.d : ℝ) ≤ X := (one_le_div dp).mp (by linarith only [tp, div.1])
  refine ⟨Nat.cast_le.mp top, ?_⟩
  have h : (X : ℝ) / t.d ≤ 3 * t.X := by linarith only [tp, div.2]
  have le := log_le_log (div_pos xp dp) h
  rw [log_div xp.ne' dp.ne', log_mul (by norm_num) (by linarith only [tp])] at le
  exact (le_log_iff_exp_le dp).mp (by
    linarith only [big, tiny, tt.upper, le, log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)])

theorem thin_fibres (hf : NoFixedPrime f) : ∀ᶠ V : ℝ in atTop,
    ∀ {level : ℕ → ℝ} {U : ℝ} {X : ℕ} {R : Table}, Scale level U V → Full f R →
    V ≤ log X → ∀ (l : Finset Window), (∀ t ∈ l, t ∈ run level U X R ∧ t.d ≤ X) →
    ∀ x : ℕ, (((l.image place).filter fun p => p.1 = x).card : ℝ) ≤ exp (0.001 * log X) := by
  filter_upwards [eventually_ge_atTop (3000 * log ((f.natDegree : ℝ) + 1))]
    with V high level U X R s full vx l valid x
  have sub : (l.image place).filter (fun p => p.1 = x) ⊆
      (((run level U X R).toFinset.filter (fun t => t.d = x)).image place) := by
    intro p hp
    obtain ⟨im, he⟩ := mem_filter.mp hp
    obtain ⟨u, hu, rfl⟩ := mem_image.mp im
    exact mem_image_of_mem _ (mem_filter.mpr ⟨List.mem_toFinset.mpr (valid u hu).1, he⟩)
  rcases ((l.image place).filter fun p => p.1 = x).eq_empty_or_nonempty with empty | ⟨p, hp⟩
  · rw [empty, card_empty, Nat.cast_zero]
    exact (exp_pos _).le
  obtain ⟨im, eq⟩ := mem_filter.mp hp
  obtain ⟨u, hu, rfl⟩ := mem_image.mp im
  change u.d = x at eq
  subst x
  obtain ⟨mem, fit⟩ := valid u hu
  have aff := run_affine s full vx mem
  have tt := terminal s full vx mem
  have dp : 0 < u.d := (Nat.zero_le _).trans_lt tt.reduced
  have le := (card_le_card sub).trans (card_image_le.trans (offset_product s full vx u.d))
  apply (Nat.cast_le (α := ℝ) |>.mpr le).trans
  rw [Nat.cast_prod]
  have price (p : ℕ) (hp : p ∈ u.d.primeFactors) :
      ((R p).card : ℝ) ≤ exp (0.001 * log p) := by
    have pr := (Nat.mem_primeFactors.mp hp).1
    rw [full p pr]
    refine (Nat.cast_le.mpr (local_bounds hf pr).1).trans ((le_add_of_nonneg_right
      (show (0 : ℝ) ≤ 1 by norm_num)).trans ?_)
    rw [← log_le_iff_le_exp (by positivity)]
    linarith only [high, tt.lower, (aff.factors p hp).1]
  refine (prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) price).trans ?_
  rw [← exp_sum, ← mul_sum, exp_le_exp]
  have eq := congrArg (fun k : ℕ => log (k : ℝ))
    (Nat.prod_primeFactors_of_squarefree aff.squarefree)
  rw [Nat.cast_prod, log_prod (fun p hp => Nat.cast_ne_zero.mpr
    (Nat.mem_primeFactors.mp hp).1.ne_zero)] at eq
  rw [eq]
  exact mul_le_mul_of_nonneg_left (log_le_log (Nat.cast_pos.mpr dp) (Nat.cast_le.mpr fit))
    (by norm_num)

theorem exceptional_weight {l : List Window} {bad : Finset Point} {g : Window → ℝ}
    (unique : (l.map place).Nodup)
    (bound : ∀ t ∈ l, 0 < t.w ∧ t.w ≤ log X ^ 2 / exp (0.9 * log X))
    (upper : ∀ t, g t ≤ 1) (support : ∀ t ∈ l, g t ≠ 0 → place t ∈ bad)
    (few : (bad.card : ℝ) ≤ 102 * exp (0.85 * log X)) :
    sum l g ≤ 102 * (log X ^ 2 / exp (0.05 * log X)) := by
  let active := l.toFinset.filter (fun t => g t ≠ 0)
  have count : active.card ≤ bad.card := by
    refine card_le_card_of_injOn place (fun t ht => support t
      (List.mem_toFinset.mp (mem_filter.mp ht).1) (mem_filter.mp ht).2) ?_
    exact fun _ ht _ hu => List.inj_on_of_nodup_map unique
      (List.mem_toFinset.mp (mem_filter.mp ht).1) (List.mem_toFinset.mp (mem_filter.mp hu).1)
  have eq : sum l g = ∑ t ∈ active, t.w * g t := by
    rw [sum, ← List.sum_toFinset _ (List.Nodup.of_map place unique)]
    exact (Finset.sum_subset (filter_subset _ _) fun t ht miss => by
      have zero : g t = 0 := by_contra fun ne => miss (mem_filter.mpr ⟨ht, ne⟩)
      rw [zero, mul_zero]).symm
  rw [eq]
  calc
    _ ≤ ∑ _t ∈ active, log X ^ 2 / exp (0.9 * log X) := by
      apply sum_le_sum
      intro t ht
      have h := bound t (List.mem_toFinset.mp (mem_filter.mp ht).1)
      exact (mul_le_of_le_one_right h.1.le (upper t)).trans h.2
    _ ≤ 102 * exp (0.85 * log X) * (log X ^ 2 / exp (0.9 * log X)) := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr count).trans few) (by positivity)
    _ = _ := by
      rw [show 0.9 * log X = 0.85 * log X + 0.05 * log X by ring, exp_add]
      field_simp

end RootSieve.Signed.Window
