import LargeSieve

namespace RootSieve.Square
open Finset Polynomial
open scoped Classical
noncomputable section

def pool (chosen : Finset ℕ) := chosen.biUnion Nat.primeFactors

def support (chosen : Finset ℕ) := (pool chosen).powerset

def indicator (R : Table) (i : ℕ) (s : Finset ℕ) : ℝ :=
  if ∀ p ∈ s, hit R 0 p i then 1 else 0

def factor (f : ℤ[X]) (R : Table) (i p : ℕ) : ℝ :=
  if hit R 0 p i then -1 else ratio f p

def G (f : ℤ[X]) (chosen : Finset ℕ) (R : Table) (i : ℕ) :=
  ∑ d ∈ chosen, ∏ p ∈ d.primeFactors, factor f R i p

def H0 (f : ℤ[X]) (chosen : Finset ℕ) :=
  ∑ d ∈ chosen, ∏ p ∈ d.primeFactors, ratio f p

/-- Value of the paired local factor when the two divisors have membership flags a,b. -/
def paired (a b : Bool) (x : ℝ) := (if a then x else 1) * (if b then x else 1)

def coeff (r : ℝ) (a b : Bool) (selected : Bool) :=
  if selected then paired a b (-1) - paired a b r else paired a b r

def term (f : ℤ[X]) (P s A B : Finset ℕ) :=
  ∏ p ∈ P, coeff (ratio f p) (decide (p ∈ A)) (decide (p ∈ B)) (decide (p ∈ s))

def lambda (f : ℤ[X]) (chosen s : Finset ℕ) :=
  if s ⊆ pool chosen then ∑ d ∈ chosen, ∑ e ∈ chosen,
    term f (pool chosen) s d.primeFactors e.primeFactors else 0

variable {f : ℤ[X]} {chosen s : Finset ℕ} {d p : ℕ}

theorem factors_subset (hd : d ∈ chosen) : d.primeFactors ⊆ pool chosen :=
  fun _ hp => mem_biUnion.mpr ⟨d, hd, hp⟩

theorem pool_prime (hp : p ∈ pool chosen) : p.Prime := by
  obtain ⟨_, _, hm⟩ := mem_biUnion.mp hp
  exact Nat.prime_of_mem_primeFactors hm

theorem survivor (f : ℤ[X]) (chosen : Finset ℕ) (R : Table) (i : ℕ)
    (avoid : ∀ p ∈ pool chosen, ¬ hit R 0 p i) : G f chosen R i = H0 f chosen := by
  apply sum_congr rfl
  intro d hd
  exact prod_congr rfl fun p hp => ite_eq_right (avoid p (factors_subset hd hp))

theorem lambda_support (h : lambda f chosen s ≠ 0) :
    ∃ d ∈ chosen, ∃ e ∈ chosen, s ⊆ d.primeFactors ∪ e.primeFactors := by
  unfold lambda at h
  split at h
  · rename_i sub
    obtain ⟨d, hd, hd'⟩ := exists_ne_zero_of_sum_ne_zero h
    obtain ⟨e, he, he'⟩ := exists_ne_zero_of_sum_ne_zero hd'
    refine ⟨d, hd, e, he, fun p hp => ?_⟩
    by_contra bad
    rw [mem_union, not_or] at bad
    apply he'
    apply prod_eq_zero (sub hp)
    simp [coeff, paired, hp, bad.1, bad.2]
  · exact (h rfl).elim

theorem subset_product (P : Finset ℕ) (F : ℕ → Bool → ℝ) :
    (∑ A ∈ P.powerset, ∏ p ∈ P, F p (decide (p ∈ A))) =
      ∏ p ∈ P, (F p true + F p false) := by
  rw [prod_add]
  apply sum_congr rfl
  intro A hA
  rw [← prod_sdiff (mem_powerset.mp hA), mul_comm]
  congr 1
  · exact prod_congr rfl fun p hp => by simp [hp]
  · exact prod_congr rfl fun p hp => by simp [(mem_sdiff.mp hp).2]

theorem lambda_eval (f : ℤ[X]) (chosen : Finset ℕ) (z : ℕ → ℝ) :
    (∑ s ∈ support chosen, lambda f chosen s * ∏ p ∈ s, z p) =
      ∑ d ∈ chosen, ∑ e ∈ chosen, ∏ p ∈ pool chosen,
        let a := decide (p ∈ d.primeFactors)
        let b := decide (p ∈ e.primeFactors)
        coeff (ratio f p) a b true * z p + paired a b (ratio f p) := by
  let P := pool chosen
  have expand (s : Finset ℕ) (hs : s ∈ support chosen) :
      lambda f chosen s * ∏ p ∈ s, z p =
        ∑ d ∈ chosen, ∑ e ∈ chosen,
          term f P s d.primeFactors e.primeFactors * ∏ p ∈ s, z p := by
    rw [lambda, ite_eq_left (mem_powerset.mp hs)]
    simp only [sum_mul, P]
  rw [sum_congr rfl expand, sum_comm]
  apply sum_congr rfl
  intro d _
  rw [sum_comm]
  apply sum_congr rfl
  intro e _
  let F (p : ℕ) (k : Bool) := coeff (ratio f p) (decide (p ∈ d.primeFactors))
    (decide (p ∈ e.primeFactors)) k * (if k then z p else 1)
  refine Eq.trans ?_ ((subset_product P F).trans ?_)
  · apply sum_congr rfl
    intro s hs
    unfold F term
    rw [prod_mul_distrib]
    congr 1
    apply prod_subset_one_on_sdiff (mem_powerset.mp hs)
    · intro p hp
      simp [(mem_sdiff.mp hp).2]
    · intro p hp
      simp [hp]
  · simp only [P, F, Bool.false_eq_true, ite_false, ite_true, mul_one]
    rfl

private theorem indicator_eq (R : Table) (i : ℕ) (s : Finset ℕ) :
    indicator R i s = ∏ p ∈ s, (if hit R 0 p i then (1 : ℝ) else 0) := by
  unfold indicator
  split
  · rename_i h
    exact (prod_eq_one fun p hp => ite_eq_left (h p hp)).symm
  · rename_i h
    push Not at h
    obtain ⟨p, hp, miss⟩ := h
    exact (prod_eq_zero hp (ite_eq_right miss)).symm

theorem square_expand (f : ℤ[X]) (chosen : Finset ℕ) (R : Table) (i : ℕ) :
    G f chosen R i ^ 2 = ∑ s ∈ support chosen, lambda f chosen s * indicator R i s := by
  simp_rw [indicator_eq]
  rw [lambda_eval, G, sq, sum_mul_sum]
  have padded (d : ℕ) (hd : d ∈ chosen) :
      (∏ p ∈ d.primeFactors, factor f R i p) =
      ∏ p ∈ pool chosen, (if decide (p ∈ d.primeFactors) then factor f R i p else 1) := by
    apply prod_subset_one_on_sdiff (factors_subset hd)
    · intro p hp
      simp [(mem_sdiff.mp hp).2]
    · intro p hp
      simp [hp]
  apply sum_congr rfl
  intro d hd
  apply sum_congr rfl
  intro e he
  rw [padded d hd, padded e he, ← prod_mul_distrib]
  apply prod_congr rfl
  intro p _
  by_cases h : hit R 0 p i <;> simp [coeff, factor, paired, h]

end
end RootSieve.Square
