import Roots
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.RingTheory.Polynomial.ScaleRoots

namespace RootSieve.SplitRoots
open Polynomial NumberField Filter

variable {K : Type} [Field K] [NumberField K]

private theorem clear_root {f : ℤ[X]} {a b : 𝓞 K} (hb : b ≠ 0)
    (h : f.eval₂ (Int.castRingHom K) (algebraMap (𝓞 K) K a / algebraMap (𝓞 K) K b) = 0) :
    ((f.map (Int.castRingHom (𝓞 K))).scaleRoots b).eval a = 0 := by
  let ι := algebraMap (𝓞 K) K
  have inj : Function.Injective ι := IsFractionRing.injective _ _
  have nz : ι b ≠ 0 := (map_ne_zero_iff ι inj).mpr hb
  have root : (f.map (Int.castRingHom (𝓞 K))).eval₂ ι (ι a / ι b) = 0 := by
    rw [eval₂_map, Subsingleton.elim (ι.comp (Int.castRingHom (𝓞 K))) (Int.castRingHom K)]
    exact h
  have eq := scaleRoots_eval₂_eq_zero ι (s := b) root
  rw [mul_div_cancel₀ _ nz, eval₂_at_apply] at eq
  exact inj (eq.trans (map_zero ι).symm)

theorem reduce_root {f : ℤ[X]} {a b : 𝓞 K} (hb : b ≠ 0)
    (h : f.eval₂ (Int.castRingHom K) (algebraMap (𝓞 K) K a / algebraMap (𝓞 K) K b) = 0)
    {p : ℕ} [Fact p.Prime] (φ : 𝓞 K →+* ZMod p) (hn : φ b ≠ 0) :
    φ a / φ b ∈ rootsAt f p := by
  have eq := congrArg φ (clear_root hb h)
  rw [← eval₂_at_apply, ← mul_div_cancel₀ (φ a) hn, scaleRoots_eval₂_mul, map_zero] at eq
  rw [mem_rootsAt f (Fact.out : p.Prime), eval_map]
  have root := (mul_eq_zero.mp eq).resolve_left (pow_ne_zero _ hn)
  rw [eval₂_map, Subsingleton.elim (φ.comp (Int.castRingHom (𝓞 K))) (Int.castRingHom (ZMod p))]
    at root
  exact root

private theorem avoid {z : 𝓞 K} (hz : z ≠ 0) :
    ∀ᶠ p : ℕ in atTop, ∀ I : Ideal (𝓞 K), Ideal.absNorm I = p → z ∉ I := by
  let J : Ideal (𝓞 K) := Ideal.span {z}
  have pos : 0 < Ideal.absNorm J := Nat.pos_of_ne_zero (by
    rw [Ne, Ideal.absNorm_eq_zero_iff, Ideal.span_singleton_eq_bot]
    exact hz)
  filter_upwards [eventually_gt_atTop (Ideal.absNorm J)] with p large I norm mem
  have dvd := Ideal.absNorm_dvd_absNorm_of_le
    (show J ≤ I from (Ideal.span_singleton_le_iff_mem I).mpr mem)
  rw [norm] at dvd
  exact large.not_ge (Nat.le_of_dvd pos dvd)

/-- Modulo a prime-norm ideal the ring of integers maps to the prime field.
The map avoids any fixed nonzero element once the prime is large enough. -/
theorem reduction {z : 𝓞 K} (hz : z ≠ 0) :
    ∀ᶠ p : ℕ in atTop, p.Prime →
      0 < Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = p} →
      ∃ φ : 𝓞 K →+* ZMod p, φ z ≠ 0 := by
  classical
  filter_upwards [avoid hz] with p good prime count
  obtain ⟨⟨I, norm⟩⟩ := (Nat.card_pos_iff.mp count).1
  let : Infinite (𝓞 K) := Infinite.of_injective _ (Nat.cast_injective (R := 𝓞 K))
  have card : Nat.card ((𝓞 K) ⧸ I) = p := (Ideal.absNorm_eq_natCard I).symm.trans norm
  let : Finite ((𝓞 K) ⧸ I) := Nat.finite_of_card_ne_zero (card.trans_ne prime.ne_zero)
  let := Fintype.ofFinite ((𝓞 K) ⧸ I)
  rw [Nat.card_eq_fintype_card] at card
  let e := (ZMod.ringEquivOfPrime _ prime card).symm
  refine ⟨e.toRingHom.comp (Ideal.Quotient.mk I), ?_⟩
  intro zero
  exact good I norm (Ideal.Quotient.eq_zero_iff_mem.mp
    (e.injective (zero.trans (map_zero e).symm)))

end RootSieve.SplitRoots
