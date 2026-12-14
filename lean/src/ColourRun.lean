import RunMean
import ColourExclude

open scoped Classical
noncomputable section
namespace RootSieve.Signed.Window
open Real Polynomial Filter Node

def covered (L : ℝ) (S : Finset (ℕ × ℤ)) (t : Window) : Prop :=
  ∃ j ∈ S, ∀ p : ℕ, p.Prime → p ∣ t.d → 0.2 * L < log p → agrees j p t.r

def missed (L : ℝ) (S : Finset (ℕ × ℤ)) (t : Window) : ℝ :=
  if covered L S t then 0 else 1

theorem missed_nonneg (L : ℝ) (S : Finset (ℕ × ℤ)) (t : Window) :
    0 ≤ missed L S t := by unfold missed; split <;> norm_num

theorem two_missed {X p q : ℕ} {R : Table} {x : ZMod p} {y : ZMod q} {S : Finset (ℕ × ℤ)}
    (xp : 0 < log X) (hp : p ∈ band (0.27 * log X) (0.28 * log X))
    (hq : q ∈ band (0.25 * log X) (0.26 * log X)) (ex : excludes S R X p q x y)
    (t : Window) : missed (log X) S (extend X (two R X p q x y) t) = 1 := by
  obtain ⟨pp, pl, _⟩ := mem_band.mp hp
  obtain ⟨qp, ql, _⟩ := mem_band.mp hq
  apply ite_eq_right
  rintro ⟨j, hj, h⟩
  apply ex t j hj
  refine ⟨h p pp ?_ (by linarith only [pl, xp]), h q qp ?_ (by linarith only [ql, xp])⟩
  · change p ∣ 1 * p * q * t.d
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left p 1) q) _
  · change q ∣ 1 * p * q * t.d
    exact dvd_mul_of_dvd_left (dvd_mul_left q _) _

theorem sum_mono {l : List Window} {g k : Window → ℝ}
    (hw : ∀ t ∈ l, 0 ≤ t.w) (le : ∀ t ∈ l, g t ≤ k t) : sum l g ≤ sum l k := by
  unfold sum
  induction l with
  | nil => simp
  | cons t ts ih =>
    rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons]
    exact add_le_add (mul_le_mul_of_nonneg_left (le t (by simp)) (hw t (by simp)))
      (ih (fun z hz => hw z (List.mem_cons_of_mem _ hz))
        (fun z hz => le z (List.mem_cons_of_mem _ hz)))

theorem sum_nonneg {l : List Window} {g : Window → ℝ}
    (hw : ∀ t ∈ l, 0 ≤ t.w) (hg : ∀ t ∈ l, 0 ≤ g t) : 0 ≤ sum l g := by
  have bound := sum_mono (g := fun _ => 0) hw hg
  simpa [sum] using bound

def continuation (c U : ℝ) (X : ℕ) (S : Finset (ℕ × ℤ)) (z : Node) : ℝ :=
  max 0 (sum (run (cut c U) U z.restart z.R) (missed (log X) S ∘ extend X z))

variable {f : ℤ[X]} {a K C c U : ℝ} {X : ℕ} {R : Table}

theorem Control.continuation_sum (ctrl : Control f a K C c U) (full : Full f R)
    (act : 2*U < log X) (S : Finset (ℕ × ℤ)) :
    total X (cut c U X) (root X R) (continuation c U X S) ≤
      sum (run (cut c U) U X R) (missed (log X) S) := by
  obtain ⟨big, _, fits⟩ := ctrl.scale.bounds X act
  have start := valid_root full (by linarith : 0 < cut c U X) fits
  rw [sum_step full big fits act]
  refine total_mono fun z hz => max_le ?_ le_rfl
  obtain ⟨vz, endpt⟩ := start.leaf hz
  exact sum_nonneg (fun _ ht =>
    (terminal ctrl.scale vz.full (ctrl.scale.lower act vz endpt) ht).positive.le)
    (fun _ _ => missed_nonneg ..)

theorem Control.continuation_lower (ctrl : Control f a K C c U) (full : Full f R)
    (act : 2*U < log X) (fits : cut c U X ≤ 0.25 * log X) (S : Finset (ℕ × ℤ))
    (p : ℕ) (hp : p ∈ band (0.27 * log X) (0.28 * log X)) (x : ZMod p) (hx : x ∈ R p)
    (q : ℕ) (hq : q ∈ band (0.25 * log X) (0.26 * log X))
    (y : ZMod q) (hy : y ∈ child R p x q) (ex : excludes S R X p q x y) :
    exp (-2 * Jacobsthal.Return.Schedule.total C c) ≤
      continuation c U X S (two R X p q x y) := by
  obtain ⟨big, _, hi⟩ := ctrl.scale.bounds X act
  have bp : 0 < cut c U X := by linarith
  have xp : 0 < log X := by linarith
  obtain ⟨valid, endpt⟩ := (valid_root full bp hi).leaf (two_mem_fixed bp fits hp hq hx hy)
  have fit := ctrl.scale.lower act valid endpt
  have bound := (ctrl.mean valid.full fit).1
  refine le_trans ?_ (le_max_right _ _)
  have eq : missed (log X) S ∘ extend X (two R X p q x y) = fun _ => 1 :=
    funext (two_missed xp hp hq ex)
  rw [eq]
  exact (exp_le_exp.mpr (mul_le_mul_of_nonpos_left (ctrl.room_le _) (by norm_num))).trans bound

end RootSieve.Signed.Window
