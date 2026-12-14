import Maximum

namespace RootSieve
open Finset Real Polynomial

def hit (R : ∀ p : ℕ, Finset (ZMod p)) (a : ℤ) (p i : ℕ) : Prop :=
  ((a + (i : ℤ) : ℤ) : ZMod p) ∈ R p

open scoped Classical in
noncomputable def survivors (R : ∀ p : ℕ, Finset (ZMod p)) (a : ℤ) (m : ℕ) :=
  (range m).filter fun i => ∀ p : ℕ, Nat.Prime p → p ^ 2 < m → ¬ hit R a p i

open scoped Classical in
noncomputable def loss (R : ∀ p : ℕ, Finset (ZMod p)) (a : ℤ) (m p : ℕ) :=
  ((survivors R a m).filter (hit R a p)).card

theorem cover_cost {R : ∀ p : ℕ, Finset (ZMod p)} {a : ℤ} {m : ℕ} {P : Finset ℕ}
    (prime : ∀ p ∈ P, Nat.Prime p) (hc : ∀ i : ℕ, i < m → ∃ p ∈ P, hit R a p i) :
    (survivors R a m).card ≤ ∑ p ∈ P.filter (fun p => m ≤ p ^ 2), loss R a m p := by
  classical
  let S := survivors R a m
  let Q := P.filter fun p => m ≤ p ^ 2
  have sub : S ⊆ Q.biUnion (fun p => S.filter (hit R a p)) := by
    intro i hi
    obtain ⟨hir, avoids⟩ := mem_filter.mp hi
    obtain ⟨p, hp, h⟩ := hc i (mem_range.mp hir)
    exact mem_biUnion.mpr ⟨p, mem_filter.mpr ⟨hp, le_of_not_gt fun lt =>
      avoids p (prime p hp) lt h⟩, mem_filter.mpr ⟨hi, h⟩⟩
  exact (card_le_card sub).trans card_biUnion_le

theorem saving_of_endpoint {f : ℤ[X]} (hf : NoFixedPrime f) {c : ℝ} (hc : 0 < c)
    (K : ℕ) (estimates : ∀ k : ℕ, K ≤ k →
      let m := ⌈(k : ℝ) ^ 2 * exp (-c * log (log k) ^ 2)⌉₊
      ∀ (P : Finset ℕ) (R : ∀ p : ℕ, Finset (ZMod p)) (a : ℤ), P.card ≤ k →
      (∀ p ∈ P, Nat.Prime p) → (∀ p : ℕ, Nat.Prime p → (R p).card = (rootsAt f p).card) →
      ∑ p ∈ P.filter (fun p => m ≤ p ^ 2), loss R a m p < (survivors R a m).card) :
    Saving f := by
  classical
  apply saving_of_eventual hf hc K
  intro k hk n hn
  obtain ⟨P, R, a, budget, tables, cover⟩ := hn
  have extend : ∀ p : ℕ, ∃ T : Finset (ZMod p),
      (p ∈ P → R p ⊆ T) ∧ T.card = (rootsAt f p).card := by
    intro p
    by_cases h : p ∈ P
    · let : Fact p.Prime := ⟨(tables p h).1⟩
      obtain ⟨T, sub, _, eq⟩ := exists_subsuperset_card_eq (subset_univ (R p))
        (tables p h).2 (card_le_card (subset_univ (rootsAt f p)))
      exact ⟨T, fun _ => sub, eq⟩
    · exact ⟨rootsAt f p, by simp [h], rfl⟩
  choose T hT using extend
  have primes := fun p h => (tables p h).1
  have lt := estimates k hk P T a budget primes (fun p _ => (hT p).2)
  by_contra! bad
  have short := Nat.ceil_le.mpr bad.le
  apply (not_le_of_gt lt)
  apply cover_cost primes
  intro i hi
  obtain ⟨p, hp, hit'⟩ := cover i (hi.trans_le short)
  exact ⟨p, hp, (hT p).1 hp hit'⟩

end RootSieve
