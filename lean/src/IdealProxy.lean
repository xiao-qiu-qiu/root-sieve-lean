import IdealRoots
import IdealMangoldtBasic
import Mathlib.FieldTheory.PrimitiveElement

namespace RootSieve
open Polynomial NumberField Filter
open NumberField.RingOfIntegers (exponent)

private theorem factorial_scale {g : ℤ[X]} (monic : g.Monic) :
    NoFixedPrime (g.scaleRoots (g.natDegree.factorial : ℤ)) := by
  classical
  intro p hp
  let : Fact p.Prime := ⟨hp⟩
  let i := Int.castRingHom (ZMod p)
  let f := g.scaleRoots (g.natDegree.factorial : ℤ)
  have lead : i g.leadingCoeff ≠ 0 := by rw [monic.leadingCoeff,map_one]; exact one_ne_zero
  by_cases small : p ≤ g.natDegree
  · have zero : i (g.natDegree.factorial : ℤ) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
        (by exact_mod_cast Nat.dvd_factorial hp.pos small)
    refine ⟨1,mt (cast_mem_rootsAt f hp 1).mpr ?_⟩
    rw [mem_rootsAt f hp]
    change ((g.scaleRoots (g.natDegree.factorial : ℤ)).map i).eval _ ≠ 0
    rw [map_scaleRoots _ _ _ lead,zero,scaleRoots_zero,(monic.map i).leadingCoeff,one_smul]
    simp
  have nz : f.map i ≠ 0 := by
    unfold f
    rw [map_scaleRoots _ _ _ lead]
    exact scaleRoots_ne_zero (monic.map i).ne_zero _
  have deg : f.natDegree = g.natDegree := natDegree_scaleRoots g _
  have few : ((f.map i).roots.toFinset).card < p :=
    (Multiset.toFinset_card_le _).trans_lt ((card_roots' _).trans_lt
      (natDegree_map_le.trans_lt (deg.trans_lt (lt_of_not_ge small))))
  by_contra! fixed
  have every : Finset.univ ⊆ (f.map i).roots.toFinset := by
    intro x _
    rw [Multiset.mem_toFinset,mem_roots nz]
    have root := (cast_mem_rootsAt f hp (x.val : ℤ)).mpr (fixed _)
    rw [Int.cast_natCast,ZMod.natCast_zmod_val,mem_rootsAt _ hp] at root
    exact root
  have count := Finset.card_le_card every
  rw [Finset.card_univ,ZMod.card] at count
  exact few.not_ge count

private theorem integral_generator (K : Type) [Field K] [NumberField K] :
    ∃ θ : 𝓞 K, (minpoly ℤ θ).natDegree = Module.finrank ℚ K := by
  obtain ⟨x,hx⟩ := Field.exists_primitive_element ℚ K
  have rank := (Field.primitive_element_iff_minpoly_natDegree_eq ℚ x).mp hx
  obtain ⟨d,hd⟩ := IsIntegral.exists_multiple_integral_of_isLocalization
    (nonZeroDivisors ℤ) x (Algebra.IsIntegral.isIntegral (R := ℚ) x)
  let θ : 𝓞 K := ⟨d • x,hd⟩
  have nz : algebraMap ℤ ℚ d.val ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective ℤ ℚ)).mpr
      (mem_nonZeroDivisors_iff_ne_zero.mp d.property)
  have eq : algebraMap (𝓞 K) K θ = algebraMap ℤ ℚ d.val • x :=
    (IsScalarTower.algebraMap_smul ℚ d.val x).symm
  refine ⟨θ,?_⟩
  rw [← natDegree_map_eq_of_injective (IsFractionRing.injective ℤ ℚ),
    ← minpoly.isIntegrallyClosed_eq_field_fractions ℚ K θ.isIntegral, eq,
    IsIntegrallyClosed.minpoly_smul nz (Algebra.IsIntegral.isIntegral x),natDegree_scaleRoots,rank]

/-- Scaling an integral generator by the factorial of the degree removes all fixed primes. -/
theorem ideal_proxy (K : Type) [Field K] [NumberField K] (degree : 2 ≤ Module.finrank ℚ K) :
    ∃ f : ℤ[X], Irreducible (f.map (Int.castRingHom ℚ)) ∧ 2 ≤ f.natDegree ∧ NoFixedPrime f ∧
      ∀ᶠ p : ℕ in atTop, p.Prime → (rootsAt f p).card = ideals K p := by
  obtain ⟨θ,rank⟩ := integral_generator K
  let d := ((minpoly ℤ θ).natDegree.factorial : ℤ)
  have dn : d ≠ 0 := Int.natCast_ne_zero.mpr (Nat.factorial_pos _).ne'
  let β := d • θ
  have eq : minpoly ℤ β = (minpoly ℤ θ).scaleRoots d :=
    IsIntegrallyClosed.minpoly_smul dn θ.isIntegral
  have full : (minpoly ℤ β).natDegree = Module.finrank ℚ K := by
    rw [eq,natDegree_scaleRoots,rank]
  refine ⟨minpoly ℤ β,?_,degree.trans_eq full.symm,?_,?_⟩
  · rw [show Int.castRingHom ℚ = algebraMap ℤ ℚ from Subsingleton.elim _ _,
      ← minpoly.isIntegrallyClosed_eq_field_fractions ℚ K β.isIntegral]
    exact minpoly.irreducible (Algebra.IsIntegral.isIntegral _)
  · rw [eq]
    exact factorial_scale (minpoly.monic θ.isIntegral)
  · filter_upwards [eventually_gt_atTop (exponent β)] with p large prime
    let : Fact p.Prime := ⟨prime⟩
    exact IdealRoots.norm_count (fun h =>
      large.not_ge (Nat.le_of_dvd (IdealRoots.exponent_pos full) h))

end RootSieve
