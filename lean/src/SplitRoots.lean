import SplitRootsReduction
import Mathlib.FieldTheory.SplittingField.Construction
import Mathlib.FieldTheory.Separable

namespace RootSieve
open Polynomial NumberField Filter

namespace SplitRoots

/-- A single nonzero numerator controls both denominators and separation of the roots. -/
theorem two_roots {K : Type} [Field K] [NumberField K] {f : ℤ[X]} {x y : K}
    (hx : f.eval₂ (Int.castRingHom K) x = 0) (hy : f.eval₂ (Int.castRingHom K) y = 0)
    (different : x ≠ y) :
    ∀ᶠ p : ℕ in atTop, p.Prime →
      0 < Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = p} → 2 ≤ (rootsAt f p).card := by
  obtain ⟨a,b,hb,rfl⟩ := IsFractionRing.div_surjective (𝓞 K) x
  obtain ⟨c,d,hd,rfl⟩ := IsFractionRing.div_surjective (𝓞 K) y
  have bn := mem_nonZeroDivisors_iff_ne_zero.mp hb
  have dn := mem_nonZeroDivisors_iff_ne_zero.mp hd
  let ι := algebraMap (𝓞 K) K
  have inj : Function.Injective ι := IsFractionRing.injective _ _
  have sep : a*d - c*b ≠ 0 := by
    intro eq
    apply different
    rw [div_eq_div_iff ((map_ne_zero_iff ι inj).mpr bn) ((map_ne_zero_iff ι inj).mpr dn),
      ← map_mul, ← map_mul, sub_eq_zero.mp eq]
  filter_upwards [reduction (mul_ne_zero (mul_ne_zero bn dn) sep)] with p good hp count
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨φ, hn⟩ := good hp count
  rw [map_mul, map_mul, map_sub, map_mul, map_mul] at hn
  obtain ⟨hbd, hsep⟩ := mul_ne_zero_iff.mp hn
  obtain ⟨bp, dp⟩ := mul_ne_zero_iff.mp hbd
  exact Finset.one_lt_card.mpr ⟨_, reduce_root bn hx φ bp, _, reduce_root dn hy φ dp,
    fun eq => hsep (sub_eq_zero.mpr ((div_eq_div_iff bp dp).mp eq))⟩

end SplitRoots

/-- The splitting field witnesses the two-root implication for degree-one primes. -/
theorem split_roots {f : ℤ[X]} (hi : Irreducible (f.map (Int.castRingHom ℚ)))
    (hd : 2 ≤ f.natDegree) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K), ∀ᶠ p : ℕ in atTop, p.Prime →
      0 < Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = p} → 2 ≤ (rootsAt f p).card := by
  classical
  let g := f.map (Int.castRingHom ℚ)
  let K := g.SplittingField
  let : NumberField K := NumberField.of_module_finite ℚ K
  have degree : g.natDegree = f.natDegree :=
    natDegree_map_eq_of_injective (Int.cast_injective (α := ℚ)) f
  have many : 1 < Fintype.card (g.rootSet K) := by
    rw [card_rootSet_eq_natDegree hi.separable (SplittingField.splits g), degree]
    exact hd
  obtain ⟨x,y,different⟩ := (Fintype.one_lt_card_iff_nontrivial.mp many).exists_pair_ne
  have root (z : g.rootSet K) : f.eval₂ (Int.castRingHom K) z.val = 0 := by
    have eq := aeval_eq_zero_of_mem_rootSet z.property
    change (f.map (Int.castRingHom ℚ)).eval₂ (algebraMap ℚ K) z.val = 0 at eq
    rw [eval₂_map,
      Subsingleton.elim ((algebraMap ℚ K).comp (Int.castRingHom ℚ)) (Int.castRingHom K)] at eq
    exact eq
  exact ⟨K, inferInstance, inferInstance,
    SplitRoots.two_roots (root x) (root y) (fun he => different (Subtype.ext he))⟩

end RootSieve
