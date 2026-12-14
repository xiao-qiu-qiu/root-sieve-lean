import LandauSandwich

noncomputable section
namespace RootSieve.Landau
open Module NumberField NumberField.mixedEmbedding fundamentalCone MeasureTheory Filter
open scoped Classical Pointwise Topology

variable (K : Type*) [Field K] [NumberField K]

def delta : ℝ := 1 / (2 * (finrank ℚ K : ℝ))

theorem delta_bounds : 0 < delta K ∧ delta K < 1 := by
  have hp : 1 ≤ (finrank ℚ K : ℝ) := Nat.one_le_cast.mpr Module.finrank_pos
  unfold delta
  constructor
  · positivity
  · rw [div_lt_iff₀ (by positivity)]
    linarith

def region (x : ℝ) := {z : mixedSpace K | z ∈ fundamentalCone K ∧ mixedEmbedding.norm z ≤ x}

theorem region_eq {x t : ℝ} (tp : 0 < t) (eq : t ^ finrank ℚ K = x) :
    region K x = t • sector K 0 := by
  rw [sector_zero]
  have iff (z : mixedSpace K) : t • z ∈ region K x ↔ z ∈ normLeOne K := by
    rw [mem_normLeOne, region, Set.mem_ofPred_eq, smul_mem_iff_mem tp.ne',
      mixedEmbedding.norm_smul, abs_of_pos tp, ← eq]
    exact and_congr_right fun _ => by
      rw [mul_le_iff_le_one_right (pow_pos tp _)]
  ext z
  constructor
  · intro hz
    exact ⟨t⁻¹ • z, (iff _).mp (by rwa [smul_inv_smul₀ tp.ne']), smul_inv_smul₀ tp.ne' z⟩
  · rintro ⟨w, hw, rfl⟩
    exact (iff w).mpr hw

theorem lattice (L : Submodule ℤ (mixedSpace K)) [DiscreteTopology L] [IsZLattice ℝ L] :
    ∃ κ C : ℝ, 0 < κ ∧ 0 < C ∧ ∀ᶠ x : ℝ in atTop,
      |(Nat.card ↥(region K x ∩ (L : Set (mixedSpace K))) : ℝ) - κ*x| ≤ C * x ^ (1-delta K) := by
  obtain ⟨R, rp, tile⟩ := cells L volume
  obtain ⟨C, d₀, cp, dp, bound⟩ := sandwich K R rp
  let c := ZLattice.covolume L volume
  have pos : 0 < c := lt_of_le_of_ne ENNReal.toReal_nonneg (ZLattice.covolume_ne_zero L volume).symm
  refine ⟨shape K 0 / c, C / c, div_pos (shape_pos K _ (by norm_num)) pos, div_pos cp pos, ?_⟩
  have lim : Tendsto (fun x : ℝ => x ^ (-delta K)) atTop (𝓝 0) :=
    tendsto_rpow_neg_atTop (delta_bounds K).1
  filter_upwards [eventually_gt_atTop (0 : ℝ), lim.eventually_le_const dp] with x xp small
  let d := x ^ (-delta K)
  let t := x ^ ((finrank ℚ K : ℝ)⁻¹)
  have tp : 0 < t := Real.rpow_pos_of_pos xp _
  have dp' : 0 < d := Real.rpow_pos_of_pos xp _
  have nz : (finrank ℚ K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
  have teq : t ^ finrank ℚ K = x := by
    unfold t
    rw [← Real.rpow_natCast, ← Real.rpow_mul xp.le, inv_mul_cancel₀ nz, Real.rpow_one]
  have deq : d ^ 2 = t⁻¹ := by
    unfold d t delta
    rw [← Real.rpow_natCast, ← Real.rpow_mul xp.le, ← Real.rpow_neg xp.le]
    congr 1
    push_cast
    ring
  have eq := region_eq K tp teq
  have hb : Bornology.IsBounded (region K x) := by
    rw [eq, sector_zero]
    exact (isBounded_normLeOne K).smul₀ t
  obtain ⟨U, uf, vol, outer, inner⟩ := tile _ hb
  let V := t⁻¹ • U
  have vf : volume V ≠ ⊤ := by
    rw [show V = t⁻¹ • U from rfl, volume.addHaar_smul_of_nonneg (inv_nonneg.mpr tp.le)]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top uf
  have est : |volume.real V - shape K 0| ≤ C * d := by
    apply bound d dp' small V vf
    · rintro y ⟨z, hz, rfl⟩
      obtain ⟨w, hw, dist⟩ := outer z hz
      rw [eq] at hw
      obtain ⟨u, hu, rfl⟩ := hw
      refine ⟨u, hu, ?_⟩
      rw [deq, mul_comm R, ← inv_smul_smul₀ tp.ne' u, dist_smul₀, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr tp)]
      exact mul_le_mul_of_nonneg_left dist (by positivity)
    · intro y h
      refine ⟨t • y, inner _ ?_, inv_smul_smul₀ tp.ne' y⟩
      intro z hz
      rw [eq]
      refine ⟨t⁻¹ • z, h _ ?_, smul_inv_smul₀ tp.ne' z⟩
      rw [deq, mul_comm R, ← inv_smul_smul₀ tp.ne' y, dist_smul₀, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr tp)]
      exact mul_le_mul_of_nonneg_left hz (by positivity)
  have veq : volume.real V =
      x⁻¹ * ((Nat.card ↥(region K x ∩ (L : Set (mixedSpace K))) : ℝ) * c) := by
    rw [measureReal_def, show V = t⁻¹ • U from rfl, volume.addHaar_smul_of_nonneg
      (inv_nonneg.mpr tp.le), ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
      mixedEmbedding.finrank, inv_pow, teq, ← measureReal_def, vol]
  have xe : x ^ (1 - delta K) = x*d := by
    rw [sub_eq_add_neg, Real.rpow_add xp, Real.rpow_one]
  rw [veq] at est
  rw [xe]
  refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left est
    (div_pos xp pos).le).trans_eq (by ring))
  rw [← abs_of_pos (div_pos xp pos), ← abs_mul]
  congr 1
  field_simp

end RootSieve.Landau
