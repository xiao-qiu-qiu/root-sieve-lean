import RecordCurve
import SampleQ14
import LowPanel

open Finset Real
open scoped Classical
noncomputable section
namespace RootSieve.Lines
open Signed Signed.Window Jacobsthal.Cartesian Jacobsthal.Denominator
open Jacobsthal.Lists (Draw kept)
open Jacobsthal.Signed.Boundary (mem_block)
open Jacobsthal.Grid (limitAt)

variable {f : Polynomial ℤ} {X p Q r : ℕ} {a ell : ℝ} {t : Window}
  {x : ZMod p} {colour : (q : ℕ) → ZMod q} {g : GroupKey (depth ell)}
  {draw : Draw (depth ell) (samples ell)} {τ : Square.Palette}

private theorem fields {Y : ℕ} {S : Finset ℕ} {A : Table}
    (success : Group.Success f S ell Y Q A colour g draw τ r)
    (ext : Marked.Extension f a (Square.cutCost f) ell Y Q S)
    (yp : 0 < Y) (tall : ell ^ 2 ≤ log Q) (wide : 10 * gap ≤ log Y) :
    g.1 ≤ Y ∧ (∀ i, g.2 i ≤ Y) ∧ (∀ i j, draw.modulus i j ≤ Y) := by
  have pos : 0 < (Y : ℝ) := Nat.cast_pos.mpr yp
  have nonneg := log_natCast_nonneg Y
  obtain ⟨s, hs, eq⟩ := mem_image.mp success.listed
  have ok := success.eligible
  have core : g.1 ≤ Y := by
    apply Nat.cast_le (α := ℝ) |>.mp
    calc
      _ ≤ Jacobsthal.Square.size s := by
        rw [← eq, ← ok.original hs]
        exact le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_prod₀ fun i _ =>
          Nat.one_le_cast.mpr (supply_mem (ok.supplied hs i)).1.one_le)
      _ ≤ exp (log Y - log Q + gain ell) := ok.upper _ hs
      _ ≤ exp (log Y) := exp_le_exp.mpr (by unfold gain; linarith only [tall, sq_nonneg ell])
      _ = _ := exp_log pos
  have slots : 1 ≤ (depth ell : ℝ) := Nat.one_le_cast.mpr ext.slots
  have bound (i : Fin (depth ell)) : base (g.2 i) ≤ log Y / 100 := by
    rw [← eq]
    have lo := (mem_bin.mp ((mem_arrangements.mp (ok.fits hs)).1 i)).2.1
    have hi := (ext.primes _ (ok.supplied hs i)).2.2
    exact lo.le.trans (hi.trans (div_le_div_of_nonneg_left nonneg (by norm_num) (by linarith)))
  refine ⟨core, ?_, ?_⟩
  · intro i
    have lo : (g.2 i : ℝ) ≤ base (g.2 i) :=
      le_mul_of_one_le_right (Nat.cast_nonneg _) (by linarith only [gap_large] : 1 ≤ gap)
    exact Nat.cast_le.mp (show (g.2 i : ℝ) ≤ Y by
      linarith only [lo, bound i, nonneg, log_le_sub_one_of_pos pos])
  · intro i j
    obtain ⟨prime, _, hi⟩ := mem_bin.mp (success.picks i j)
    exact Nat.cast_le.mp ((log_le_log_iff (Nat.cast_pos.mpr prime.pos) pos).mp
      (by linarith only [hi, bound i, wide, nonneg]))

theorem encode {Y : ℕ} {S : Finset ℕ} {A : Table}
    {group : GroupKey (depth (log (log X)))}
    {sample : Draw (depth (log (log X))) (samples (log (log X)))}
    (success : Group.Success f S (log (log X)) Y Q A colour group sample τ r)
    (ext : Marked.Extension f a (Square.cutCost f) (log (log X)) Y Q S)
    (yp : 0 < Y) (qp : 0 < Q) (tall : log (log X) ^ 2 ≤ log Q)
    (large : 10 * gap ≤ log Y) (hp : p ∈ Panel.first t.X)
    (big : 2000 ≤ log t.X) (top : log t.X ≤ 2 * terminalScale X)
    (hY : Y = Panel.length t.X p) (upper : log (2 * (Q : ℝ)) < 0.365 * log Y) :
    (Data.mk p Y Q x.val group sample τ r).stamp ∈ book (log (log X)) (capacity X) ∧
      Q ≤ limitAt X := by
  obtain ⟨core, levels, draws⟩ := fields success ext yp tall large
  have yt : log Y ≤ log t.X := by
    rw [hY]
    exact (Panel.height big hp).1.trans (sub_le_self _ (log_natCast_nonneg _))
  have qt : log Q ≤ terminalScale X := by
    rw [log_mul (by norm_num) (Nat.cast_pos.mpr qp).ne'] at upper
    linarith only [upper, yt, top, big, log_nonneg (by norm_num : (1 : ℝ) ≤ 2)]
  have prime := (mem_band.mp hp).1
  have pp : p ≤ capacity X := (expFloor_iff prime.pos _).mpr
    (by linarith only [top, big, (mem_band.mp hp).2.2])
  have y : Y ≤ capacity X := (expFloor_iff yp _).mpr (yt.trans top)
  have q : Q ≤ capacity X := (expFloor_iff qp _).mpr (by linarith only [qt, top, big])
  let : NeZero p := ⟨prime.ne_zero⟩
  exact ⟨Data.in_book _ pp y q (ZMod.val_lt x) (core.trans y) success.valid.reduced
    (fun i => (levels i).trans y) (fun i j => (draws i j).trans y), (expFloor_iff qp _).mpr qt⟩

end RootSieve.Lines
