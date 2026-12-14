import IdealRootsScale

namespace RootSieve
open NumberField Polynomial Filter
open NumberField.RingOfIntegers (exponent)
open IdealRoots

/-- The prime-norm ideal counts in the field of a root agree with the local root counts
away from the leading coefficient and the exponent of the integral generator. -/
theorem ideal_roots_adjoin {f : ℤ[X]} [irr : Fact (Irreducible (f.map (algebraMap ℤ ℚ)))] :
    let K := AdjoinRoot (f.map (algebraMap ℤ ℚ))
    ∃ θ : 𝓞 K, 0 < exponent θ ∧ ∀ p : ℕ, p.Prime → ¬(p : ℤ) ∣ f.leadingCoeff →
      ¬ p ∣ exponent θ →
      (rootsAt f p).card = Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = p} := by
  let g := f.map (algebraMap ℤ ℚ)
  let K := AdjoinRoot g
  have hg : g ≠ 0 := irr.out.ne_zero
  have hx : aeval (AdjoinRoot.root g) g = 0 := by
    have eq : algebraMap ℚ K = AdjoinRoot.of g := Subsingleton.elim _ _
    rw [aeval_def, eq, AdjoinRoot.eval₂_root]
  obtain ⟨θ, eq⟩ := scale_minpoly irr.out (AdjoinRoot.root g) hx
  have nz : f.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr fun h =>
    hg (by simp [g, h])
  have rank : (minpoly ℤ θ).natDegree = Module.finrank ℚ K := by
    rw [← natDegree_C_mul nz, ← eq, natDegree_scaleRoots]
    have deg : g.natDegree = f.natDegree :=
      natDegree_map_eq_of_injective (IsFractionRing.injective ℤ ℚ) _
    exact deg.symm.trans (AdjoinRoot.powerBasis hg).finrank.symm
  refine ⟨θ, exponent_pos rank, fun p hp lead good => ?_⟩
  have : Fact p.Prime := ⟨hp⟩
  exact (roots_scale eq hp lead).trans (norm_count good)

theorem ideal_roots {f : ℤ[X]} (irr : Irreducible (f.map (algebraMap ℤ ℚ)))
    (deg : 2 ≤ f.natDegree) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K),
      ∀ᶠ p : ℕ in atTop, p.Prime →
        (rootsAt f p).card = Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = p} := by
  have : Fact (Irreducible (f.map (algebraMap ℤ ℚ))) := ⟨irr⟩
  refine ⟨AdjoinRoot (f.map (algebraMap ℤ ℚ)), inferInstance, inferInstance, ?_⟩
  obtain ⟨θ, pos, same⟩ := ideal_roots_adjoin (f := f)
  have nz : f.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr fun h => by simp [h] at deg
  filter_upwards [eventually_gt_atTop f.leadingCoeff.natAbs, eventually_gt_atTop (exponent θ)]
    with p hp he prime
  refine same p prime (fun h => hp.not_ge ?_) (fun h => he.not_ge (Nat.le_of_dvd pos h))
  exact Nat.le_of_dvd (Int.natAbs_pos.mpr nz) (by simpa using Int.natAbs_dvd_natAbs.mpr h)

end RootSieve
