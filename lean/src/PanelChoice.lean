import PanelCount
import PanelGeometry

namespace RootSieve.Signed.Panel
open Real

def Choice (a K B : ℝ) (X : ℕ) (R : Table) : Prop :=
  ∃ p ∈ first X, ∃ x ∈ R p, ∃ Q : ℕ, ∃ c : (q : ℕ) → ZMod q,
    let Y := length X p
    let A := child R p x
    let P := labelled A Q
    0.36 * log Y ≤ log Q ∧ log (2 * (Q : ℝ)) < 0.365 * log Y ∧
    (Q : ℝ) / (B * log Q) ≤ P.card ∧ (∀ q ∈ P, c q ∈ A q) ∧
    (∑ q ∈ P, error a A Y q (c q)) ≤ B * P.card * energy a K R X

end RootSieve.Signed.Panel
