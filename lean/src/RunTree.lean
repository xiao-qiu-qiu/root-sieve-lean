import ReturnSize
import ReturnDecode
import ReturnAffine

noncomputable section
namespace RootSieve.Signed
open Real Polynomial

structure Window where
  X : ℕ
  R : Table
  d : ℕ
  r : ℕ
  w : ℝ

namespace Window

def start (X : ℕ) (R : Table) : Window := ⟨X, R, 1, 0, 1⟩

def extend (X : ℕ) (z : Node) (t : Window) : Window :=
  ⟨t.X, t.R, z.d * t.d, z.r + z.d * t.r, Node.mass X z * t.w⟩

def run (level : ℕ → ℝ) (U : ℝ) (X : ℕ) (R : Table) : List Window :=
  if 2 * U < log X then
    (Node.leaves (level X) (Node.root X R)).flatMap fun z =>
      if z.restart < X then (run level U z.restart z.R).map (extend X z) else []
  else [start X R]
termination_by X

def sum (l : List Window) (pay : Window → ℝ) : ℝ :=
  (l.map fun t => t.w * pay t).sum

variable {f : ℤ[X]} {X : ℕ} {R : Table} {level : ℕ → ℝ} {U : ℝ}

theorem stop (small : log X ≤ 2 * U) : run level U X R = [start X R] := by
  rw [run, ite_eq_right (not_lt.mpr small)]

theorem step (full : Full f R) (big : 16 ≤ level X) (fits : level X ≤ log X / 3)
    (active : 2 * U < log X) :
    run level U X R = (Node.leaves (level X) (Node.root X R)).flatMap fun z =>
      (run level U z.restart z.R).map (extend X z) := by
  rw [run, ite_eq_left active]
  have init := Node.valid_root full (by linarith : 0 < level X) fits
  apply List.flatMap_congr
  intro z mem
  obtain ⟨valid, endpt⟩ := init.leaf mem
  rw [ite_eq_left (valid.restart_shrink big endpt).2.2]

theorem sum_step (full : Full f R) (big : 16 ≤ level X) (fits : level X ≤ log X / 3)
    (active : 2 * U < log X) (pay : Window → ℝ) :
    sum (run level U X R) pay =
      Node.total X (level X) (Node.root X R)
        (fun z => sum (run level U z.restart z.R) (pay ∘ extend X z)) := by
  rw [step full big fits active, Node.total, sum]
  induction Node.leaves (level X) (Node.root X R) with
  | nil => simp
  | cons z zs ih =>
    rw [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons, ih]
    congr 1
    unfold sum
    rw [List.map_map]
    induction run level U z.restart z.R with
    | nil => simp
    | cons t ts ht =>
      rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, mul_add, ht]
      simp only [Function.comp_apply, extend, mul_assoc]

theorem sum_single (X : ℕ) (R : Table) (pay : Window → ℝ) :
    sum [start X R] pay = pay (start X R) := by simp [sum, start]

end Window
end RootSieve.Signed
