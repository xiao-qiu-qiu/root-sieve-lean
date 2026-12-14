import LowPanelChoice
import GroupHarvest

namespace RootSieve.Signed.Panel
open Real Filter Polynomial
open Square (cutCost cutCost_pos bigTerms bigTerms_spec lambda colours discrepancy)
open Jacobsthal.Denominator (gain)
open Jacobsthal.Square (size)

/-- A low-energy terminal window supplies a labelled panel with a fixed family of moduli. -/
theorem low {f : ℤ[X]} (hf : NoFixedPrime f) (q1 : BandQ1 (fun p => (rootsAt f p).card))
    {a K D c : ℝ} (ha : 0 < a) (hk : 0 < K)
    (asym : ∀ t : ℝ, 1 ≤ t → |sqSum (ratio f) (exp t) - a*t| ≤ D)
    (pos : ∀ᶠ m : ℕ in atTop, ∀ R : Table, Full f R → 1 ≤ energy a K R m) (hc : 0 < c) :
    ∃ B : ℝ, 0 < B ∧ ∃ η : ℝ, 0 < η ∧ ∀ᶠ X : ℕ in atTop,
      ∀ m : ℕ, c * log X ^ (0.01 : ℝ) / 2 ≤ log m → log m ≤ 2 * log X ^ (0.01 : ℝ) →
      ∀ R : Table, Full f R → energy a K R m ≤ η * log (log X)^2 →
      ∃ p ∈ first m, ∃ x ∈ R p, ∃ Q : ℕ, ∃ colour : (q : ℕ) → ZMod q,
        let ell := log (log X)
        let Y := length m p
        let A := child R p x
        let P := labelled A Q
        let S := chosen f a ell Y Q
        let T := bigTerms f ell Y Q S
        0.36 * log Y ≤ log Q ∧ log (2 * (Q : ℝ)) < 0.365 * log Y ∧
        (Q : ℝ) / (B * log Q) ≤ P.card ∧ (∀ q ∈ P, colour q ∈ A q) ∧
        (∑ q ∈ P, error a A Y q (colour q)) ≤ B * P.card * energy a K R m ∧
        Marked.Extension f a (cutCost f) ell Y Q S ∧ 10 ≤ log Y - log Q ∧
        gain ell ≤ (log Y - log Q)/10 ∧ Full f A ∧ 0 < Y ∧ 0 < Q ∧ P.Nonempty ∧
        ell^2 ≤ log Q ∧ (Q : ℝ) ≤ exp (2*ell) * P.card ∧
        2*cutCost f*ell ≤ 9*gain ell ∧ Group.Eligible ell (log Y - log Q) Q T ∧
        (∀ s ∈ T, |Group.weight f S s| ≤ exp (gain ell/20)) ∧
        (∀ s ∈ T, exp (log Y - log Q - 2*cutCost f*ell) < size s) ∧
        (P.card : ℝ) * ((Y : ℝ) / Q) ≤
          ∑ q ∈ P, ∑ s ∈ T, ∑ σ ∈ colours A s, lambda f S s * discrepancy Y q (colour q) s σ := by
  obtain ⟨B, hb, choosePanel⟩ := q10 hf q1 ha hk asym pos
  let η := 0.0000001 / (40*B)
  refine ⟨B, hb, η, by unfold η; positivity, ?_⟩
  have ll : Tendsto (fun X : ℕ => log (log X)) atTop atTop :=
    tendsto_log_atTop.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [terminal_late hc choosePanel, panel_scale hc hb,
    Marked.panel_extension_for hf q1 ha asym (cutCost_pos f) hc,
    ll.eventually (Square.truncate hf ha), ll.eventually_ge_atTop (3000000 * cutCost f)]
    with X chooseX scale extend truncate large m base cap R full cheap
  obtain ⟨p,hp,x,hx,Q,colour,lo,hi,many,valid,err⟩ := chooseX m base R full
  let ell := log (log X)
  let Y := length m p
  let A := child R p x
  let P := labelled A Q
  have fa : Full f A := pull_full full _ _
  obtain ⟨hy,hq,ne,tall,mass,top⟩ := scale m base cap p hp Q P lo hi many
  obtain ⟨S,ext,gap,slack⟩ := extend m base p hp Q lo hi
  have fixed := chosen_spec ⟨S,ext⟩
  change 3000000 * cutCost f ≤ ell at large
  have ep : 0 ≤ ell := le_trans (mul_nonneg (by norm_num) (cutCost_pos f).le) large
  have room : 2*cutCost f*ell ≤ 9*gain ell := by
    unfold gain
    linarith only [mul_le_mul_of_nonneg_right large ep, mul_nonneg (cutCost_pos f).le ep]
  have budget : B * energy a K R m ≤ gain ell/40 := by
    refine (mul_le_mul_of_nonneg_left cheap hb.le).trans_eq ?_
    unfold η gain ell
    field_simp
  refine ⟨p,hp,x,hx,Q,colour,lo,hi,many,valid,err,fixed,gap,slack,fa,hy,hq,ne,tall,mass,
    room,Group.eligible fixed room,fun _ hs => Group.weight_bound hs,
    fun _ hs => (bigTerms_spec fa hs).2.2.1,?_⟩
  exact truncate fa fixed hy hq (by linarith only [gap]) (by linarith only [gap,slack])
    top colour err budget

end RootSieve.Signed.Panel
