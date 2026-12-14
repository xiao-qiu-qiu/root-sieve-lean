import RunFactorCount
import RunAffine
import RunDecode

namespace RootSieve.Signed.Window
open Real Polynomial Finset
open scoped Classical

/-- Reduced offsets modulo a squarefree divisor are determined by their prime coordinates. -/
theorem offset_crt {d r s : ℕ} (hd : Squarefree d) (hr : r < d) (hs : s < d)
    (eq : ∀ p ∈ d.primeFactors, (r : ZMod p) = s) : r = s := by
  have oneWay {a b : ℕ} (ha : a < d) (hlt : b < a)
      (same : ∀ p ∈ d.primeFactors, (a : ZMod p) = b) : False := by
    have pos : 0 < a - b := Nat.sub_pos_of_lt hlt
    have dvd : d ∣ a - b := by
      have sub : d.primeFactors ⊆ (a - b).primeFactors := by
        intro p hp
        refine Nat.mem_primeFactors.mpr ⟨(Nat.mem_primeFactors.mp hp).1, ?_, pos.ne'⟩
        rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hlt.le, same p hp, sub_self]
      simpa only [Nat.prod_primeFactors_of_squarefree hd] using
        (Nat.prod_primeFactors_dvd_iff pos.ne').mpr sub
    exact (Nat.le_of_dvd pos dvd).not_gt ((Nat.sub_le _ _).trans_lt ha)
  exact le_antisymm (le_of_not_gt fun h => oneWay hr h eq)
    (le_of_not_gt fun h => oneWay hs h (fun p hp => (eq p hp).symm))

variable {f : ℤ[X]} {c U V : ℝ} {X : ℕ} {R : Table} {level : ℕ → ℝ}

theorem offset_product (s : Scale level U V) (full : Full f R) (vx : V ≤ log X) (d : ℕ) :
    ((run level U X R).toFinset.filter (fun t => t.d = d)).card ≤
      ∏ p ∈ d.primeFactors, (R p).card := by
  let F (t : Window) : ∀ p ∈ d.primeFactors, ZMod p := fun p _ => t.r
  rw [← card_pi]
  apply card_le_card_of_injOn F
  · intro t ht
    obtain ⟨ht', hd⟩ := mem_filter.mp ht
    have aff := run_affine s full vx (List.mem_toFinset.mp ht')
    exact mem_pi.mpr fun p hp => aff.hit p (hd.symm ▸ hp)
  · intro t ht u hu he
    obtain ⟨ht', htd⟩ := mem_filter.mp ht
    obtain ⟨hu', hud⟩ := mem_filter.mp hu
    have mt := List.mem_toFinset.mp ht'
    have mu := List.mem_toFinset.mp hu'
    have sq := (run_affine s full vx mt).squarefree
    have tr := (terminal s full vx mt).reduced
    have ur := (terminal s full vx mu).reduced
    rw [htd] at sq tr
    rw [hud] at ur
    have hr := offset_crt sq tr ur (fun p hp => congrArg (fun g => g p hp) he)
    exact List.inj_on_of_nodup_map (run_nodup s full vx) mt mu
      (Prod.ext (htd.trans hud.symm) hr)

theorem offset_card (hf : NoFixedPrime f) (hc : 0 < c) (hsmall : c ≤ 1/10)
    (hu : 1 ≤ U) (s : Scale (cut c U) U (c*U/2)) (full : Full f R)
    (vx : c*U/2 ≤ log X) (d : ℕ) :
    (((run (cut c U) U X R).toFinset.filter (fun t => t.d = d)).card : ℝ) ≤
      exp ((1/c) * (1 + log (log X)) ^ (0.98 : ℝ) *
        (Jacobsthal.Return.Schedule.rank (log X / U) : ℝ) * log ((f.natDegree : ℝ) + 1)) := by
  rcases ((run (cut c U) U X R).toFinset.filter (fun t => t.d = d)).eq_empty_or_nonempty
    with empty | ⟨t, ht⟩
  · rw [empty, card_empty, Nat.cast_zero]
    exact (exp_pos _).le
  obtain ⟨ht', hd⟩ := mem_filter.mp ht
  have count := factor_count hc hsmall hu s full vx (List.mem_toFinset.mp ht')
  rw [hd] at count
  have card := Nat.cast_le (α := ℝ) |>.mpr (offset_product s full vx d)
  rw [Nat.cast_prod] at card
  refine card.trans ?_
  calc
    _ ≤ ∏ _p ∈ d.primeFactors, ((f.natDegree : ℝ) + 1) := by
      apply prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _)
      intro p hp
      have prime := (Nat.mem_primeFactors.mp hp).1
      rw [full p prime]
      exact (Nat.cast_le.mpr (local_bounds hf prime).1).trans (le_add_of_nonneg_right zero_le_one)
    _ = exp (d.primeFactors.card * log ((f.natDegree : ℝ) + 1)) := by
      rw [prod_const, exp_nat_mul, exp_log (by positivity)]
    _ ≤ _ := exp_le_exp.mpr (mul_le_mul_of_nonneg_right count
      (log_nonneg (le_add_of_nonneg_left (Nat.cast_nonneg _))))

theorem offset_count (hf : NoFixedPrime f) (hc : 0 < c) (hsmall : c ≤ 1/10)
    (hu : 1 ≤ U) (s : Scale (cut c U) U (c*U/2)) (full : Full f R)
    (vx : c*U/2 ≤ log X) (d : ℕ) :
    (((run (cut c U) U X R).filter (fun t => decide (t.d = d))).length : ℝ) ≤
      exp ((1/c) * (1 + log (log X)) ^ (0.98 : ℝ) *
        (Jacobsthal.Return.Schedule.rank (log X / U) : ℝ) * log ((f.natDegree : ℝ) + 1)) := by
  have nodup := List.Nodup.of_map _ (run_nodup s full vx)
  rw [← List.toFinset_card_of_nodup (nodup.filter _)]
  have eq : ((run (cut c U) U X R).filter (fun t => decide (t.d = d))).toFinset =
      (run (cut c U) U X R).toFinset.filter (fun t => t.d = d) := by
    ext t
    simp
  rw [eq]
  exact offset_card hf hc hsmall hu s full vx d

end RootSieve.Signed.Window
