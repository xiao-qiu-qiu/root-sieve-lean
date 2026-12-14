import NormCRT

namespace RootSieve
open NumberField Polynomial

theorem root_transport {K : Type} [Field K] [NumberField K] {α β : 𝓞 K} {p : ℕ}
    (hp : p.Prime) (g : ℤ[X]) (lift : (p : 𝓞 K) ∣ α - aeval β g)
    {r : ZMod p} (hr : r ∈ rootsAt (minpoly ℤ β) p) :
    aeval r g ∈ rootsAt (minpoly ℤ α) p := by
  let : NeZero p := ⟨hp.ne_zero⟩
  let n : ℤ := r.val
  have nr : (n : ZMod p) = r := by rw [show n = (r.val : ℤ) from rfl, Int.cast_natCast, ZMod.natCast_zmod_val]
  have divides := (norm_value_iff β hp n).mpr (by rwa [nr])
  have hd : p ∣ Ideal.absNorm (Ideal.span {((n : 𝓞 K) - β)}) := by
    rw [Ideal.absNorm_span_singleton]
    simpa using Int.natAbs_dvd_natAbs.mpr divides
  obtain ⟨P, _, under, dvd⟩ := Ideal.exists_isMaximal_dvd_of_dvd_absNorm' hp _ hd
  have mem := (Ideal.span_singleton_le_iff_mem _).mp (Ideal.dvd_iff_le.mp dvd)
  let i := algebraMap ℤ (𝓞 K)
  have cast (z : ℤ) : i z = (z : 𝓞 K) := by simp [i, algebraMap_int_eq]
  have transport (z : ℤ) (γ : 𝓞 K) (h : i z - γ ∈ P) (f : ℤ[X]) :
      i (f.eval z) - aeval γ f ∈ P := by
    have diff := sub_dvd_eval_sub (i z) γ (f.map i)
    rw [eval_map_apply, eval_map, ← aeval_def] at diff
    exact Ideal.mem_of_dvd P diff h
  have base : (p : 𝓞 K) ∈ P := by
    have h : (p : ℤ) ∈ P.under ℤ := by rw [under, Ideal.mem_span_singleton]
    change i (p : ℤ) ∈ P at h
    rwa [cast, Int.cast_natCast] at h
  have eval : i (g.eval n) - α ∈ P := by
    have h := P.sub_mem (transport n β (by rw [cast]; exact mem) g) (Ideal.mem_of_dvd P lift base)
    rwa [sub_sub_sub_cancel_right] at h
  have root : (minpoly ℤ α).eval (g.eval n) ∈ P.under ℤ := by
    have h := transport _ α eval (minpoly ℤ α)
    rwa [minpoly.aeval, sub_zero] at h
  rw [under, Ideal.mem_span_singleton] at root
  have eq : aeval r g = ((g.eval n : ℤ) : ZMod p) := by
    rw [← nr, aeval_def, ← eval_map, algebraMap_int_eq]
    exact eval_map_apply (p := g) (f := Int.castRingHom (ZMod p)) n
  rw [eq]
  exact (cast_mem_rootsAt _ hp _).mpr root

end RootSieve
