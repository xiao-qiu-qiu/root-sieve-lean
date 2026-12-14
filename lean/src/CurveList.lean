import LowRecord

open Finset Real Filter
open scoped Classical
noncomputable section
namespace RootSieve.Lines
open Signed Signed.Window Jacobsthal.Cartesian
open Jacobsthal.Grid (limitAt)

theorem collection {f : Polynomial ℤ} (hf : NoFixedPrime f) (a : ℝ) :
    ∀ᶠ X : ℕ in atTop, ∀ R : Table, Full f R →
      ∃ curves : Finset (Curve (limitAt X)), (curves.card : ℝ) ≤ exp (0.001 * log X) ∧
        ∀ u : Data (log (log X)), Data.Usable f (Panel.chosen f a (log (log X))) X u →
          ∀ d r : ℕ, d ≤ X → r ≤ X →
          Data.accepts f (Panel.chosen f a (log (log X))) X u R d r →
            ∃ curve ∈ curves, curve.through d r := by
  have uniform : ∀ᶠ X : ℕ in atTop, ∀ (R : Table), Full f R →
      ∀ u : Data (log (log X)), Data.Usable f (Panel.chosen f a (log (log X))) X u →
        ∃ curve : Curve (limitAt X), ∀ d r : ℕ, d ≤ X → r ≤ X →
          Data.accepts f (Panel.chosen f a (log (log X))) X u R d r → curve.through d r := by
    filter_upwards [fast_rate f.natDegree] with X fast R full u h
    exact Data.curve_at hf fast R full u h
  filter_upwards [uniform, book_size] with X lift bound R full
  let ell := log (log X)
  let choose := Panel.chosen f a ell
  let used := (book ell (capacity X)).filter fun code =>
    ∃ u : Data ell, Data.Usable f choose X u ∧ u.stamp = code
  have assign (entry : ↥used) : ∃ curve : Curve (limitAt X),
      ∀ u : Data ell, Data.Usable f choose X u → u.stamp = entry.val →
        ∀ d r : ℕ, d ≤ X → r ≤ X → Data.accepts f choose X u R d r → curve.through d r := by
    obtain ⟨v, hv, same⟩ := (mem_filter.mp entry.property).2
    obtain ⟨curve, h⟩ := lift R full v hv
    refine ⟨curve, ?_⟩
    intro u hu eq d r hd hr hit
    rw [Data.accepts_eq hu hv (eq.trans same.symm)] at hit
    exact h d r hd hr hit
  choose make good using assign
  refine ⟨used.attach.image make, ?_, ?_⟩
  · refine (Nat.cast_le.mpr (card_image_le.trans ?_)).trans bound
    rw [card_attach]
    exact card_le_card (filter_subset _ _)
  intro u hu d r hd hr hit
  let entry : ↥used := ⟨u.stamp, mem_filter.mpr ⟨hu.encoded, u, hu, rfl⟩⟩
  exact ⟨make entry, mem_image_of_mem _ (mem_attach _ _), good entry u hu rfl d r hd hr hit⟩

theorem curves {f : Polynomial ℤ} (hf : NoFixedPrime f)
    (q1 : BandQ1 (fun p => (rootsAt f p).card)) {a D K C c : ℝ}
    (ha : 0 < a) (hk : 0 < K) (hc : 0 < c)
    (asym : ∀ t : ℝ, 1 ≤ t → |sqSum (ratio f) (exp t) - a * t| ≤ D)
    (ctrl : ∀ᶠ U : ℝ in atTop, Control f a K C c U) : Curves f a K c := by
  have lg : Tendsto (fun X : ℕ => log X) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have pos : ∀ᶠ X : ℕ in atTop, ∀ R : Table, Full f R → 1 ≤ energy a K R X := by
    obtain ⟨U, control⟩ := ctrl.exists
    filter_upwards [lg.eventually_ge_atTop (c*U/2)] with m h
    exact control.one m h
  obtain ⟨η, hp, records⟩ := low_record hf q1 ha hk hc asym pos
  refine ⟨η, hp, ?_⟩
  filter_upwards [collection hf a, records, terminal_growth.eventually ctrl,
    lg.eventually_ge_atTop 1000, Grid.small_height, active_eventually]
    with X lists low control big tiny act R full
  obtain ⟨curves, size, hit⟩ := lists R full
  refine ⟨curves, size, ?_⟩
  intro t ht cheap
  have fit : c * terminalScale X / 2 ≤ log X := by
    linarith only [mul_le_mul_of_nonneg_right control.small control.up.le, act, control.up]
  have tt := terminal control.scale full fit ht
  have aff := run_affine control.scale full fit ht
  obtain ⟨u, hu, pass⟩ := low R t tt aff cheap
  have size := (tt.fits control.scale.positive big tiny).1
  exact hit u hu t.d t.r size (tt.reduced.le.trans size) pass

end RootSieve.Lines
