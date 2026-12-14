import RecordFields

open Finset Real Filter
open scoped Classical
noncomputable section
namespace RootSieve.Lines
open Signed Signed.Window Jacobsthal.Cartesian Jacobsthal.Denominator
open Jacobsthal.Lists (kept)

private theorem accepted_of_hits {X p Q : ℕ} {R : Table} {t : Window} {x : ZMod p}
    {colour : (q : ℕ) → ZMod q} {test : ℕ → ℕ → ℝ} (aff : RunAffine X R t)
    (big : 2000 ≤ log t.X) (hp : p ∈ Panel.first t.X)
    (upper : log (2 * (Q : ℝ)) < 0.365 * log (Panel.length t.X p))
    (valid : ∀ q ∈ Panel.labelled (child t.R p x) Q, colour q ∈ child t.R p x q)
    (coverage : let P := Panel.labelled (child t.R p x) Q
                (P.card : ℝ) * exp (-2 * gain (log (log X))) ≤
                  ((P.filter fun q => (colour q).val ∈
                    kept test (exp (-1.2 * gain (log (log X)))) q).card : ℝ)) :
    accepted R (Panel.labelled (child t.R p x) Q)
      (pulled p x.val (kept test (exp (-1.2 * gain (log (log X)))))) (rate X) t.d t.r := by
  let P := Panel.labelled (child t.R p x) Q
  let lists := kept test (exp (-1.2 * gain (log (log X))))
  refine ⟨P.filter fun q => (colour q).val ∈ lists q, filter_subset _ _, ?_, ?_⟩
  · rw [div_eq_mul_inv, rate, ← exp_nat_mul, ← exp_neg, Nat.cast_ofNat, ← neg_mul]
    exact coverage
  intro q hq
  obtain ⟨mem, hit⟩ := mem_filter.mp hq
  exact restore aff big hp upper (mem_filter.mp mem).1 (valid q mem) hit

theorem low_record {f : Polynomial ℤ} (hf : NoFixedPrime f)
    (q1 : BandQ1 (fun p => (rootsAt f p).card)) {a D K c : ℝ}
    (ha : 0 < a) (hk : 0 < K) (hc : 0 < c)
    (asym : ∀ t : ℝ, 1 ≤ t → |sqSum (ratio f) (exp t) - a * t| ≤ D)
    (pos : ∀ᶠ m : ℕ in atTop, ∀ R : Table, Full f R → 1 ≤ energy a K R m) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ X : ℕ in atTop, ∀ (R : Table) (t : Window),
      Terminal f (terminalScale X) (c*terminalScale X/2) X t → RunAffine X R t →
      value a K t ≤ η * log (log X)^2 →
      ∃ u : Data (log (log X)), Data.Usable f (Panel.chosen f a (log (log X))) X u ∧
        Data.accepts f (Panel.chosen f a (log (log X))) X u R t.d t.r := by
  obtain ⟨_, _, η, he, step⟩ := Panel.low hf q1 ha hk asym pos hc
  have lg : Tendsto (fun X : ℕ => log X) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have ll : Tendsto (fun X : ℕ => log (log X)) atTop atTop := tendsto_log_atTop.comp lg
  refine ⟨η, he, ?_⟩
  filter_upwards [step, ll.eventually (Sample.q14 f), ll.eventually_ge_atTop 1,
      Panel.terminal_late hc (lg.eventually_ge_atTop 2000),
      Panel.terminal_late hc (lg.eventually_ge_atTop (20 * gap))]
    with X panel q14 large high wide R t tt aff cheap
  have big := high t.X tt.lower
  obtain ⟨p,hp,x,_,Q,colour,lo,hi,_,valid,_,ext,_,_,fa,hy,hq,_,tall,mass,_,_,_,_,profit⟩ :=
    panel t.X tt.lower tt.upper t.R tt.full cheap
  obtain ⟨g, draw, τ, r, success, cover, sparse⟩ := q14 fa ext hy hq lo tall mass profit
  let u : Data (log (log X)) := ⟨p, Panel.length t.X p, Q, x.val, g, draw, τ, r⟩
  have hY := Panel.height big hp
  have long : 10 * gap ≤ log (Panel.length t.X p) := by
    linarith only [hY.2.2, wide t.X tt.lower, big]
  obtain ⟨encoded, cap⟩ := encode (x := x) success ext hy hq tall long hp big tt.upper rfl hi
  have eq := labelled_eq fa Q
  refine ⟨u, ⟨⟨success.eligible, success.origin⟩, encoded, cap, ?_, ?_, tall, ?_, ?_⟩, ?_⟩
  · exact (one_le_pow₀ large).trans tall
  · change log (2 * (Q : ℝ)) ≤ log X
    linarith only [hi, hY.1, aff.shrink, big, log_natCast_nonneg p]
  · rw [eq] at mass
    exact mass
  · rw [eq] at sparse
    exact sparse
  · have pass := accepted_of_hits aff big hp hi valid cover
    rw [eq] at pass
    exact pass

end RootSieve.Lines
