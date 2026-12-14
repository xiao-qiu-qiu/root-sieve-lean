import GroupTerms
import CostTerms
import RecordBudget

open Finset Real
open scoped Classical
noncomputable section
namespace RootSieve.Lines
open Jacobsthal.Cartesian Jacobsthal.Denominator Jacobsthal.Lists

structure Data (ell : ℝ) where
  p : ℕ
  Y : ℕ
  Q : ℕ
  b : ℕ
  g : GroupKey (depth ell)
  draw : Draw (depth ell) (samples ell)
  τ : Square.Palette
  r : ℕ

namespace Data
variable {ell : ℝ} {f : Polynomial ℤ} {choose : ℕ → ℕ → Finset ℕ}

def stamp (u : Data ell) : Stamp ell :=
  (u.p, u.Y, u.Q, u.b, u.g, u.r, u.draw.modulus, fun i j => (u.τ (u.draw.modulus i j)).val)

def test (f : Polynomial ℤ) (choose : ℕ → ℕ → Finset ℕ) (u : Data ell) :=
  let S := choose u.Y u.Q
  Sample.score u.Y (Group.terms f S (Square.bigTerms f ell u.Y u.Q S) ell u.g u.draw u.τ)

def slopes (f : Polynomial ℤ) (choose : ℕ → ℕ → Finset ℕ) (u : Data ell) :=
  pulled u.p u.b (kept (u.test f choose) (exp (-1.2 * gain ell)))

structure Decodable (f : Polynomial ℤ) (choose : ℕ → ℕ → Finset ℕ) (u : Data ell) : Prop where
  eligible : Group.Eligible ell (log u.Y - log u.Q) u.Q
    (Square.bigTerms f ell u.Y u.Q (choose u.Y u.Q))
  origin : ∀ q ∈ u.g.1.primeFactors, (u.r : ZMod q) = u.τ q

theorem reconstruct {u v : Data ell} (left : Decodable f choose u)
    (right : Decodable f choose v) (same : u.stamp = v.stamp) :
    u.Q = v.Q ∧ u.slopes f choose = v.slopes f choose := by
  simp only [stamp, Prod.mk.injEq] at same
  obtain ⟨prime, width, start, baseEq, group, residue, picks, colours⟩ := same
  have core := left.origin
  rw [group, residue] at core
  rw [picks] at colours
  have eq : Group.terms f (choose v.Y v.Q) (Square.bigTerms f ell v.Y v.Q (choose v.Y v.Q))
      ell v.g v.draw u.τ = Group.terms f (choose v.Y v.Q)
        (Square.bigTerms f ell v.Y v.Q (choose v.Y v.Q)) ell v.g v.draw v.τ := by
    apply Group.terms_congr right.eligible
    · exact fun q hq => (core q hq).symm.trans (right.origin q hq)
    intro i j
    let : NeZero (v.draw.modulus i j) := ⟨(v.draw.prime i j).ne_zero⟩
    exact ZMod.val_injective _ (congrFun (congrFun colours i) j)
  refine ⟨start, ?_⟩
  unfold slopes test
  dsimp only
  rw [prime, baseEq, width, start, group, ← eq]
  have changeDraw {S T} : Group.terms f S T ell v.g u.draw u.τ =
      Group.terms f S T ell v.g v.draw u.τ := by
    funext i
    unfold Group.terms
    rw [picks]
  rw [changeDraw]

theorem in_book (u : Data ell) {limit : ℕ}
    (p : u.p ≤ limit) (y : u.Y ≤ limit) (q : u.Q ≤ limit) (b : u.b < u.p)
    (core : u.g.1 ≤ limit) (r : u.r < u.g.1)
    (bins : ∀ i, u.g.2 i ≤ limit) (draw : ∀ i j, u.draw.modulus i j ≤ limit) :
    u.stamp ∈ book ell limit := by
  have fits {m : ℕ} (h : m ≤ limit) : m ∈ range (limit + 1) := mem_range.mpr (Nat.lt_succ_of_le h)
  simp only [stamp, book, mem_product]
  refine ⟨fits p, fits y, fits q, fits (b.le.trans p),
    ⟨fits core, Fintype.mem_piFinset.mpr fun i => fits (bins i)⟩, fits (r.le.trans core),
    Fintype.mem_piFinset.mpr fun i => Fintype.mem_piFinset.mpr fun j => fits (draw i j),
    Fintype.mem_piFinset.mpr fun i => Fintype.mem_piFinset.mpr fun j => ?_⟩
  let : NeZero (u.draw.modulus i j) := ⟨(u.draw.prime i j).ne_zero⟩
  exact fits ((ZMod.val_lt _).le.trans (draw i j))

end Data
end RootSieve.Lines
