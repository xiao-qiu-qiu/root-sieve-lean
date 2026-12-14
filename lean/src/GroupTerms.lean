import GroupCatalog
import GroupColour
import SampleModel
import JacobsthalProgression

namespace RootSieve.Group
open Finset Polynomial Real Square
open Jacobsthal.Cartesian Jacobsthal.Denominator Jacobsthal.Lists
open Jacobsthal.Signed.Boundary (block mem_block)
open scoped Classical
noncomputable section

def weight (f : ℤ[X]) (S s : Finset ℕ) :=
  lambda f S s * ((∏ p ∈ s, (rootsAt f p).card : ℕ) : ℝ)

def available (T : Finset (Finset ℕ)) (ell : ℝ) (g : GroupKey (depth ell))
    (t : Fin (depth ell) → ℕ) := ∃ s ∈ T, key ell s = g ∧ chooseTuple ell s = t

def term (f : ℤ[X]) (S : Finset ℕ) (T : Finset (Finset ℕ)) (ell : ℝ)
    (g : GroupKey (depth ell)) (t : Fin (depth ell) → ℕ) (τ : Palette) : Sample.Term :=
  if h : available T ell g t then
    ⟨h.choose, restrict τ h.choose, weight f S h.choose⟩
  else ⟨∅, restrict τ ∅, 0⟩

def terms (f : ℤ[X]) (S : Finset ℕ) (T : Finset (Finset ℕ)) (ell : ℝ)
    (g : GroupKey (depth ell)) (draw : Draw (depth ell) (samples ell)) (τ : Palette)
    (i : Choice (depth ell) (samples ell)) :=
  term f S T ell g (fun k => draw.modulus k (i k)) τ

variable {f : ℤ[X]} {S s : Finset ℕ} {T : Finset (Finset ℕ)} {ell H : ℝ} {Q r : ℕ}
  {g : GroupKey (depth ell)} {draw : Draw (depth ell) (samples ell)} {τ τ' : Palette}

theorem terms_congr (ok : Eligible ell H Q T) (same : ∀ p ∈ g.1.primeFactors, τ p = τ' p)
    (picks : ∀ i j, τ (draw.modulus i j) = τ' (draw.modulus i j)) :
    terms f S T ell g draw τ = terms f S T ell g draw τ' := by
  funext i
  unfold terms term
  split
  · rename_i h
    obtain ⟨hs, eq, tuple⟩ := h.choose_spec
    have sub := ok.unpack hs
    rw [eq, tuple] at sub
    congr 1
    funext p hp
    rw [← sub] at hp
    rcases mem_union.mp hp with hp | hp
    · exact same p hp
    · obtain ⟨k, _, rfl⟩ := mem_image.mp hp
      exact picks k (i k)
  · congr 1
    funext p hp
    exact (notMem_empty p hp).elim

theorem origin {a : ℕ} (ha : 0 < a) (τ : Palette) :
    ∃ r < a, ∀ p ∈ a.primeFactors, (r : ZMod p) = τ p := by
  have prime (p : ℕ) (hp : p ∈ a.primeFactors) := Nat.prime_of_mem_primeFactors hp
  obtain ⟨j, hj⟩ := Nat.chineseRemainderOfFinset (fun p => (τ p).val) id a.primeFactors
    (fun p hp => (prime p hp).ne_zero)
    (fun p hp q hq => (Nat.coprime_primes (prime p hp) (prime q hq)).mpr)
  refine ⟨j % a, Nat.mod_lt _ ha, ?_⟩
  intro p hp
  let : NeZero p := ⟨(prime p hp).ne_zero⟩
  apply (ZMod.val_injective p)
  rw [ZMod.val_natCast, Nat.mod_mod_of_dvd _ (Nat.dvd_of_mem_primeFactors hp)]
  exact (show j % p = (τ p).val % p from hj p hp).trans (Nat.mod_eq_of_lt (ZMod.val_lt _))

private theorem hits {a j : ℕ} (hr : r < a) (free : Squarefree a)
    (hrτ : ∀ p ∈ a.primeFactors, (r : ZMod p) = τ p)
    (sub : a.primeFactors ⊆ s) (hit : pattern s j = restrict τ s) : j % a = r := by
  refine hit_core (table := fun p => (τ p).val) hr free ?_ sub ?_
  · intro p hp
    rw [← hrτ p hp, ZMod.val_natCast, Nat.mod_mod]
  · unfold Jacobsthal.Square.hit
    rw [ite_eq_left (by
      intro p hp
      have eq : (j : ZMod p) = τ p := congrFun (congrFun hit p) hp
      change j % p = (τ p).val % p
      rw [← eq, ZMod.val_natCast, Nat.mod_mod])]
    exact one_ne_zero

private theorem source (i : Choice (depth ell) (samples ell))
    (nz : (terms f S T ell g draw τ i).coeff ≠ 0) :
    ∃ s ∈ T, key ell s = g ∧ chooseTuple ell s = (fun k => draw.modulus k (i k)) ∧
      terms f S T ell g draw τ i = ⟨s, restrict τ s, weight f S s⟩ := by
  unfold terms term at *
  split at nz
  · rename_i h
    obtain ⟨hs, eq, tuple⟩ := h.choose_spec
    exact ⟨h.choose, hs, eq, tuple, dite_eq_left h⟩
  · exact (nz rfl).elim

theorem fresh (ok : Eligible ell H Q T) {q : ℕ} (hq : q ∈ block Q)
    (i : Choice (depth ell) (samples ell)) (nz : (terms f S T ell g draw τ i).coeff ≠ 0) :
    q ∉ (terms f S T ell g draw τ i).s := by
  obtain ⟨s, hs, _, _, eq⟩ := source i nz
  rw [eq]
  exact fun h => (mem_block.mp hq).1.not_ge (ok.primes s hs q h).2.le

theorem valid (ok : Eligible ell H Q T) (listed : g ∈ T.image (key ell))
    (hr : r < g.1) (hrτ : ∀ p ∈ g.1.primeFactors, (r : ZMod p) = τ p)
    (bound : ∀ s ∈ T, |weight f S s| ≤ exp (gain ell/20)) :
    Sample.Valid Q g.1 r draw (terms f S T ell g draw τ) (exp (gain ell/20)) := by
  refine ⟨hr, ?_, ?_, ?_, ?_, ?_⟩
  · intro q hq
    obtain ⟨s, hs, eq⟩ := mem_image.mp listed
    rw [← eq]
    obtain ⟨lo, _, prime⟩ := mem_block.mp hq
    apply prime.coprime_iff_not_dvd.mpr
    intro dvd
    have mem := prime.mem_primeFactors dvd (ok.core hs).1.ne_zero
    rw [(ok.core hs).2] at mem
    exact lo.not_ge (ok.primes s hs q (mem_sdiff.mp mem).1).2.le
  · intro i
    by_cases h : (terms f S T ell g draw τ i).coeff = 0
    · rw [h, abs_zero]
      exact (exp_pos _).le
    obtain ⟨s, hs, _, _, eq⟩ := source i h
    rw [eq]
    exact bound s hs
  · intro i nz
    obtain ⟨s, hs, _, _, eq⟩ := source i nz
    rw [eq]
    exact fun p hp => (ok.primes s hs p hp).1
  · intro i nz
    obtain ⟨s, hs, eq, _, ht⟩ := source i nz
    have core := ok.core hs
    rw [eq] at core
    rw [ht]
    exact fun _ hit => hits hr core.1 hrτ (core.2 ▸ sdiff_subset) hit
  · intro i nz k
    obtain ⟨s, hs, eq, tuple, ht⟩ := source i nz
    rw [ht]
    have factor : draw.modulus k (i k) ∈ factors (chooseTuple ell s) := by
      rw [tuple]
      exact mem_image_of_mem _ (mem_univ k)
    refine ⟨(mem_inter.mp ((Square.tuple_spec (ok.marked s hs)).2 factor)).1, ?_⟩
    have core := ok.core hs
    rw [eq] at core
    have prime := draw.prime k (i k)
    apply prime.coprime_iff_not_dvd.mpr
    intro dvd
    have mem := prime.mem_primeFactors dvd core.1.ne_zero
    rw [core.2] at mem
    exact (mem_sdiff.mp mem).2 factor

end
end RootSieve.Group
