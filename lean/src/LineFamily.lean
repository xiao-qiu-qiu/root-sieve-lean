import LineProduct
import JacobsthalCurve
import Compress

open Finset Real
open scoped Classical
noncomputable section
namespace RootSieve.Lines
open Jacobsthal.Signed.Boundary (block mem_block)
open Jacobsthal.Interpolation (Line Hits orderAt bounded_interpolation line_product_bound)
open Jacobsthal.Cartesian (Curve)

/-- At a tested prime, the horizontal coordinate is the accumulated modulus, and the
vertical coordinate is the accumulated offset. -/
def passes (R : Table) (slopes : ℕ → Finset ℕ) (d r q : ℕ) : Prop :=
  ∃ u ∈ slopes q, (r : ZMod q) + d * (u : ZMod q) ∈ R q

def accepted (R : Table) (P : Finset ℕ) (slopes : ℕ → Finset ℕ) (F : ℝ) (d r : ℕ) : Prop :=
  ∃ H ⊆ P, (P.card : ℝ) / F ^ 2 ≤ H.card ∧ ∀ q ∈ H, passes R slopes d r q

private theorem family (R : Table) (slopes : ℕ → Finset ℕ)
    {P : Finset ℕ} {Q : ℕ} (sub : P ⊆ block Q) :
    ∃ (n : ℕ) (lines : Fin n → Line),
      n = ∑ q ∈ P, (R q).card * (slopes q).card ∧
      (∀ i, (lines i).modulus ≤ 2 * Q) ∧
      ∀ (d r : ℕ) (H : Finset ℕ), H ⊆ P → (∀ q ∈ H, passes R slopes d r q) →
        Hits lines H d r := by
  let entries : Finset (Σ q : ℕ, ZMod q × ℕ) := P.sigma fun q => R q ×ˢ slopes q
  let code := Fintype.equivFin ↥entries
  let make (e : ↥entries) : Line :=
    ⟨e.val.1, (mem_block.mp (sub (mem_sigma.mp e.property).1)).2.2, e.val.2.1, e.val.2.2⟩
  refine ⟨Fintype.card ↥entries, fun i => make (code.symm i), ?_, ?_, ?_⟩
  · simp only [Fintype.card_coe, entries, card_sigma, card_product]
  · intro i
    exact (mem_block.mp (sub (mem_sigma.mp (code.symm i).property).1)).2.1
  intro d r H inside hit q hq
  obtain ⟨u, hu, ok⟩ := hit q hq
  let e : ↥entries := ⟨⟨q, (r : ZMod q) + d * (u : ZMod q), u⟩,
    mem_sigma.mpr ⟨inside hq, mem_product.mpr ⟨ok, hu⟩⟩⟩
  refine ⟨code e, ?_⟩
  simp only [code.symm_apply_apply]
  refine ⟨rfl, ?_⟩
  change ((r : ℤ) : ZMod q) = (r : ZMod q) + d * (u : ZMod q) - u * ((d : ℤ) : ZMod q)
  rw [Int.cast_natCast, Int.cast_natCast, mul_comm (u : ZMod q), add_sub_cancel_right]

theorem interpolate {P : Finset ℕ} {Q X degree limit : ℕ} {F : ℝ}
    (R : Table) (slopes : ℕ → Finset ℕ) (sub : P ⊆ block Q)
    (bound : ∀ q ∈ P, (R q).card ≤ degree)
    (large : 100 ≤ F) (top : 1 ≤ log X) (fast : 100 * log X ≤ F)
    (above : 1 ≤ log Q) (upper : log (2 * (Q : ℝ)) ≤ log X)
    (room : F ^ 4 ≤ ((degree * Q : ℕ) : ℝ)) (fits : (degree : ℝ) ≤ F ^ 4)
    (cap : Q ≤ limit) (many : 100 * ((degree * Q : ℕ) : ℝ) ≤ F * P.card)
    (few : (∑ q ∈ P, ((slopes q).card : ℝ)) ≤ 2 * (Q : ℝ) * P.card / F ^ 100) :
    ∃ curve : Curve limit, ∀ d r : ℕ, d ≤ X → r ≤ X →
      accepted R P slopes F d r → curve.through d r := by
  obtain ⟨n, lines, eq, bounded, encode⟩ := family R slopes sub
  obtain ⟨height, table, cost, nonzero, _, _, vanish⟩ :=
    bounded_interpolation lines (orderAt (degree * Q) F)
  have count : (n : ℝ) ≤ 2 * ((degree * Q : ℕ) : ℝ) * P.card / F ^ 100 := by
    rw [eq, Nat.cast_sum, Nat.cast_mul]
    calc
      _ ≤ ∑ q ∈ P, (degree : ℝ) * (slopes q).card := by
        exact sum_le_sum fun q hq => by
          rw [Nat.cast_mul]
          exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (bound q hq)) (Nat.cast_nonneg _)
      _ = (degree : ℝ) * ∑ q ∈ P, ((slopes q).card : ℝ) := (mul_sum ..).symm
      _ ≤ _ := (mul_le_mul_of_nonneg_left few (Nat.cast_nonneg degree)).trans_eq (by ring)
  have fp : 0 < F := by linarith
  have short : orderAt (degree * Q) F ≤ limit := by
    refine le_trans ?_ cap
    apply Nat.cast_le (α := ℝ) |>.mp
    refine (Nat.floor_le (show 0 ≤ ((degree * Q : ℕ) : ℝ) / F ^ 4 by positivity)).trans ?_
    rw [div_le_iff₀ (by positivity), Nat.cast_mul, mul_comm (Q : ℝ)]
    exact mul_le_mul_of_nonneg_right fits (Nat.cast_nonneg _)
  have xp : 1 ≤ X := Nat.one_le_cast (α := ℝ) |>.mp
    ((log_pos_iff (Nat.cast_nonneg X)).mp (by linarith only [top])).le
  refine ⟨⟨_, short, table, nonzero⟩, ?_⟩
  rintro d r hd hr ⟨H, inside, common, hit⟩
  exact vanish d r X H xp (by simpa using hd) (by simpa using hr) (encode d r H inside hit)
    (force large top fast above upper room rfl many count
      (cost.trans (line_product_bound bounded _)) (inside.trans sub) common)

end RootSieve.Lines
