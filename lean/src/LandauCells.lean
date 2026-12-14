import LandauVolume

noncomputable section
namespace RootSieve.Landau
open Module MeasureTheory Bornology ZSpan
open scoped Classical

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (L : Submodule ℤ E)
  [DiscreteTopology L] [IsZLattice ℝ L] (μ : Measure E) [Measure.IsAddHaarMeasure μ]

theorem cells :
    ∃ R : ℝ, 0 < R ∧ ∀ S : Set E, IsBounded S →
      ∃ U : Set E, μ U ≠ ⊤ ∧ μ.real U = (Nat.card ↥(S ∩ (L : Set E)) : ℝ) * ZLattice.covolume L μ ∧
        (∀ y ∈ U, ∃ x ∈ S, dist x y ≤ R) ∧
        (∀ y : E, (∀ x : E, dist y x ≤ R → x ∈ S) → y ∈ U) := by
  let b := Free.chooseBasis ℤ L
  let B := b.ofZLatticeBasis ℝ
  let F := fundamentalDomain B
  have hb : IsBounded F := fundamentalDomain_isBounded B
  have hm : MeasurableSet F := fundamentalDomain_measurableSet B
  have hfin : μ F ≠ ⊤ := (hb.measure_lt_top).ne
  have hf : μ.real F = ZLattice.covolume L μ :=
    (ZLattice.covolume_eq_measure_fundamentalDomain L μ (ZLattice.isAddFundamentalDomain b μ)).symm
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hb
  let cell (x : E) := (fun y => -x + y) ⁻¹' F
  have vol (x : E) : μ (cell x) = μ F := measure_preimage_add _ _ _
  have tiling (y : E) : ∃! x : L, y ∈ cell x := by
    have ex : ∃! z : L, z +ᵥ y ∈ F := by
      have h := exist_unique_vadd_mem_fundamentalDomain B y
      unfold B at h
      rw [Basis.ofZLatticeBasis_span] at h
      exact h
    obtain ⟨z, hz, hz'⟩ := ex
    refine ⟨-z, ?_, ?_⟩
    · change -(↑(-z) : E) + y ∈ F
      simpa only [Submodule.coe_neg, neg_neg] using (show (z : E) + y ∈ F from hz)
    · intro x hx
      exact neg_eq_iff_eq_neg.mp (hz' (-x) hx)
  have diameter (x y : E) (hy : y ∈ cell x) : dist x y ≤ max 1 R := by
    rw [dist_comm, dist_eq_norm, sub_eq_neg_add]
    exact (hR _ hy).trans (le_max_right _ _)
  refine ⟨max 1 R, by positivity, ?_⟩
  intro S hs
  let P := S ∩ (L : Set E)
  have finite : P.Finite := by
    have h := setFinite_inter B hs
    unfold B at h
    rw [Basis.ofZLatticeBasis_span] at h
    exact h
  let p := finite.toFinset
  have mem (x : E) : x ∈ p ↔ x ∈ S ∧ x ∈ L := finite.mem_toFinset
  have disj : Set.PairwiseDisjoint (↑p) cell := by
    intro x hx z hz ne
    apply Set.disjoint_left.mpr
    intro y hxy hzy
    exact ne (congrArg Subtype.val ((tiling y).unique
      (show y ∈ cell (⟨x, (mem x).mp hx |>.2⟩ : L) from hxy)
      (show y ∈ cell (⟨z, (mem z).mp hz |>.2⟩ : L) from hzy)))
  have fm (x : E) (_ : x ∈ p) : μ (cell x) ≠ ⊤ := by rw [vol]; exact hfin
  refine ⟨⋃ x ∈ p, cell x, ?_, ?_, ?_, ?_⟩
  · exact (measure_biUnion_finset_le p cell).trans_lt
      (ENNReal.sum_lt_top.mpr fun x hx => lt_top_iff_ne_top.mpr (fm x hx)) |>.ne
  · rw [measureReal_biUnion_finset disj (fun _ _ => hm.preimage (by fun_prop)) fm]
    simp_rw [measureReal_def, vol, ← measureReal_def, hf, Finset.sum_const, nsmul_eq_mul]
    rw [show p.card = Nat.card ↥P from Set.ncard_eq_toFinset_card P finite |>.symm]
  · intro y hy
    obtain ⟨x, hx, hxy⟩ := Set.mem_iUnion₂.mp hy
    exact ⟨x, ((mem x).mp hx).1, diameter x y hxy⟩
  · intro y all
    obtain ⟨x, hx, _⟩ := tiling y
    refine Set.mem_iUnion₂.mpr ⟨x, (mem _).mpr ⟨all x ?_, x.property⟩, hx⟩
    rw [dist_comm]
    exact diameter _ _ hx

end RootSieve.Landau
