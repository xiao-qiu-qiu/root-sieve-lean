import LineFamily
import PanelChoice
import RunAffine

open Finset Real
open scoped Classical
noncomputable section
namespace RootSieve.Lines
open Signed Signed.Window Jacobsthal.Cartesian Jacobsthal.Lists
open Jacobsthal.Signed.Boundary (block mem_block)

theorem pulled_size {Q : ℕ} {P : Finset ℕ} (inside : P ⊆ block Q)
    (p b : ℕ) (test : ℕ → ℕ → ℝ) (u : ℝ) :
    (∑ q ∈ P, ((pulled p b (kept test u) q).card : ℝ)) ≤
      2 * (Q : ℝ) * P.card * density P test u := by
  rcases P.eq_empty_or_nonempty with emp | ne
  · rw [emp, sum_empty, card_empty, Nat.cast_zero, mul_zero, zero_mul]
  have pos : 0 < (P.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr ne)
  rw [Jacobsthal.Lists.density, mul_assoc (2 * (Q : ℝ)), mul_div_cancel₀ _ pos.ne', mul_sum]
  refine sum_le_sum fun q hq => ?_
  obtain ⟨_, top, prime⟩ := mem_block.mp (inside hq)
  have qp := Nat.cast_pos (α := ℝ) |>.mpr prime.pos
  exact (Nat.cast_le.mpr (pulled_card p b _ q)).trans
    ((mul_div_cancel₀ _ qp.ne').symm.le.trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast top) (by positivity)))

variable {X Q p q : ℕ} {R : Table} {t : Window} {x : ZMod p}

theorem restore (aff : RunAffine X R t) (big : 2000 ≤ log t.X)
    (hp : p ∈ Panel.first t.X)
    (upper : log (2 * (Q : ℝ)) < 0.365 * log (Panel.length t.X p))
    (hq : q ∈ block Q) {y : ZMod q} (hy : y ∈ child t.R p x q)
    {lists : ℕ → Finset ℕ} (kept : y.val ∈ lists q) :
    passes R (pulled p x.val lists) t.d t.r q := by
  obtain ⟨pp, above, _⟩ := mem_band.mp hp
  obtain ⟨_, small, qp⟩ := mem_block.mp hq
  have lt := log_le_log (Nat.cast_pos.mpr qp.pos) (show (q : ℝ) ≤ 2 * Q by exact_mod_cast small)
  have height := (Panel.height big hp).1
  have pq : p.Coprime q := (Nat.coprime_primes pp qp).mpr (by
    intro eq
    have : log p = log q := by rw [eq]
    linarith only [this, above, height, lt, upper, big])
  have dq : t.d.Coprime q := by
    refine (qp.coprime_iff_not_dvd.mpr fun dvd => ?_).symm
    have factor := (aff.factors q (qp.mem_primeFactors dvd aff.squarefree.ne_zero)).1
    linarith only [above, height, lt, upper, big, factor]
  let : NeZero q := ⟨qp.ne_zero⟩
  have localHit : hit (child t.R p x) 0 q y.val := by
    simpa only [hit, zero_add, Int.cast_natCast, ZMod.natCast_zmod_val] using hy
  have first := pull_hit pq localHit
  rw [hit, aff.table q dq] at first
  have next : hit (pull R t.r t.d) 0 q (x.val + p * y.val) := by
    simpa only [hit, zero_add, Nat.cast_add] using first
  have orig := pull_hit dq next
  refine ⟨_, mem_image.mpr ⟨y.val, kept, rfl⟩, ?_⟩
  simpa only [hit, Int.cast_add, Int.cast_mul, Int.cast_natCast, Nat.cast_mul, ZMod.natCast_mod]
    using orig

end RootSieve.Lines
