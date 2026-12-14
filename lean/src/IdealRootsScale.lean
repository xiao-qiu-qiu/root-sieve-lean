import IdealRootsIndex
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed

namespace RootSieve.IdealRoots
open NumberField Polynomial

theorem scale_minpoly {f : ℤ[X]} (irr : Irreducible (f.map (algebraMap ℤ ℚ)))
    {K : Type*} [Field K] [NumberField K] (x : K)
    (hx : aeval x (f.map (algebraMap ℤ ℚ)) = 0) :
    ∃ θ : 𝓞 K, f.scaleRoots f.leadingCoeff = C f.leadingCoeff * minpoly ℤ θ := by
  let i := algebraMap ℤ ℚ
  have inj : Function.Injective i := IsFractionRing.injective ℤ ℚ
  have h : aeval x f = 0 := by rwa [aeval_map_algebraMap] at hx
  let θ : 𝓞 K := ⟨f.leadingCoeff • x, isIntegral_leadingCoeff_smul f x h⟩
  have nz : i f.leadingCoeff ≠ 0 := by
    rw [← leadingCoeff_map_of_injective inj]
    exact leadingCoeff_ne_zero.mpr irr.ne_zero
  have scale : algebraMap (𝓞 K) K θ = i f.leadingCoeff • x := by
    change f.leadingCoeff • x = _
    exact (IsScalarTower.algebraMap_smul ℚ f.leadingCoeff x).symm
  have eq : f.map i = C (i f.leadingCoeff) * minpoly ℚ x := by
    rw [← leadingCoeff_map_of_injective inj]
    exact minpoly.Irreducible.eq_minpoly irr hx
  refine ⟨θ, Polynomial.map_injective i inj ?_⟩
  rw [map_scaleRoots _ _ _ nz, Polynomial.map_mul, map_C,
    ← minpoly.isIntegrallyClosed_eq_field_fractions ℚ K θ.isIntegral,
    scale, IsIntegrallyClosed.minpoly_smul nz (Algebra.IsIntegral.isIntegral x),
    eq, mul_scaleRoots_of_noZeroDivisors, scaleRoots_C]

theorem roots_scale {f g : ℤ[X]} {d : ℤ} (eq : f.scaleRoots d = C d * g)
    {p : ℕ} (hp : p.Prime) (hd : ¬(p : ℤ) ∣ d) :
    (rootsAt f p).card = (rootsAt g p).card := by
  let : Fact p.Prime := ⟨hp⟩
  let i := Int.castRingHom (ZMod p)
  have nz : i d ≠ 0 := mt (ZMod.intCast_zmod_eq_zero_iff_dvd d p).mp hd
  have mem (x : ZMod p) : x ∈ rootsAt f p ↔ i d * x ∈ rootsAt g p := by
    rw [mem_rootsAt _ hp, mem_rootsAt _ hp, eval_map, eval_map]
    have rel := scaleRoots_eval₂_mul (p := f) i x d
    rw [eq, eval₂_mul, eval₂_C] at rel
    exact (mul_eq_zero_iff_left (pow_ne_zero f.natDegree nz)).symm.trans
      ((congrArg (· = 0) rel.symm).to_iff.trans (mul_eq_zero_iff_left nz))
  refine Finset.card_bij (fun x _ => i d * x) (fun x hx => (mem x).mp hx)
    (fun _ _ _ _ eq => mul_left_cancel₀ nz eq) ?_
  intro y hy
  refine ⟨y / i d, (mem _).mpr ?_, mul_div_cancel₀ y nz⟩
  simpa only [mul_div_cancel₀ _ nz] using hy

end RootSieve.IdealRoots
