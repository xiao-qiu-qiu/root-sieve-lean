import SquareCRT
import JacobsthalSampling
import JacobsthalBandSieve

noncomputable section
namespace RootSieve.Sample
open Real Finset Square Jacobsthal.Lists
open Jacobsthal.Signed.Boundary (block)
open scoped Classical

structure Term where
  s : Finset ℕ
  σ : Colour s
  coeff : ℝ

variable {h n : ℕ}

def score (Y : ℕ) (terms : Choice h n → Term) (q c : ℕ) :=
  ((n : ℝ) ^ h)⁻¹ * ∑ i, (terms i).coeff * discrepancy Y q (c : ZMod q) (terms i).s (terms i).σ

def length (Y a r : ℕ) := (Y + a - 1 - r) / a

structure Valid (Q a r : ℕ) (draw : Draw h n) (terms : Choice h n → Term) (M : ℝ) : Prop where
  reduced : r < a
  unit : ∀ q ∈ block Q, Nat.Coprime q a
  bound : ∀ i, |(terms i).coeff| ≤ M
  primes : ∀ i, (terms i).coeff ≠ 0 → ∀ p ∈ (terms i).s, Nat.Prime p
  core : ∀ i, (terms i).coeff ≠ 0 → ∀ j : ℕ, pattern (terms i).s j = (terms i).σ → j % a = r
  drawn : ∀ i, (terms i).coeff ≠ 0 → ∀ k,
    draw.modulus k (i k) ∈ (terms i).s ∧ Nat.Coprime (draw.modulus k (i k)) a

def entry (a r : ℕ) (terms : Choice h n → Term) (i : Choice h n) (t : ℕ) :=
  if pattern (terms i).s (r + a * t) = (terms i).σ then (terms i).coeff else 0

end RootSieve.Sample
