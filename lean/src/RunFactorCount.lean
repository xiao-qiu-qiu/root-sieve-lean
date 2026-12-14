import RunGeometry
import RunScale

namespace RootSieve.Signed.Window
open Real Polynomial Finset Node

variable {f : ℤ[X]} {c U : ℝ} {X : ℕ} {R : Table} {t : Window}

private theorem round_factors {z : Node} (hc : 0 < c) (hu : 1 ≤ U)
    (active : 2 * U < log X) (valid : Valid f X (cut c U X) z)
    (aff : Affine X (cut c U X) R z) :
    (z.d.primeFactors.card : ℝ) ≤ (1/c) * (1 + log (log X)) ^ (0.98 : ℝ) := by
  have up := zero_lt_one.trans_le hu
  have lx : 0 < log X := by linarith
  have dp : 0 < (z.d : ℝ) := by exact_mod_cast valid.dpos
  have bound : (z.d.primeFactors.card : ℝ) * cut c U X ≤ log X := by
    have hd := valid.hpos
    rw [valid.height, log_div valid.xpos.ne' dp.ne'] at hd
    have eq := congrArg (fun k : ℕ => log (k : ℝ))
      (Nat.prod_primeFactors_of_squarefree aff.squarefree)
    rw [Nat.cast_prod, log_prod (fun p hp => Nat.cast_ne_zero.mpr
      (Nat.mem_primeFactors.mp hp).1.ne_zero)] at eq
    rw [← nsmul_eq_mul, ← sum_const]
    exact (sum_le_sum fun p hp => (aff.factors p hp).2.1).trans
      (eq.le.trans (by linarith))
  let y := 1 + log (log X / U)
  have yp : 0 < y := by
    have h := log_nonneg ((one_le_div up).mpr (by linarith : U ≤ log X))
    unfold y
    linarith
  have yl : y ≤ 1 + log (log X) := by
    unfold y
    exact add_le_add le_rfl (log_le_log (div_pos lx up) (div_le_self lx.le hu))
  calc
    _ ≤ 1/c * y ^ (0.98 : ℝ) := by
      change (z.d.primeFactors.card : ℝ) * (c * y ^ (-0.98 : ℝ) * log X) ≤ log X at bound
      rw [Real.rpow_neg yp.le] at bound
      field_simp at bound ⊢
      linarith only [bound]
    _ ≤ _ := mul_le_mul_of_nonneg_left (rpow_le_rpow yp.le yl (by norm_num)) (by positivity)

theorem factor_count (hc : 0 < c) (_hsmall : c ≤ 1/10) (hu : 1 ≤ U)
    (s : Scale (cut c U) U (c*U/2)) (full : Full f R) (vx : c*U/2 ≤ log X)
    (mem : t ∈ run (cut c U) U X R) :
    (t.d.primeFactors.card : ℝ) ≤ (1/c) * (1 + log (log X)) ^ (0.98 : ℝ) *
      (Jacobsthal.Return.Schedule.rank (log X / U) : ℝ) := by
  induction X using Nat.strong_induction_on generalizing R t with
  | ind X ih =>
    have lx := s.positive.trans vx
    have ln := log_nonneg lx
    have up := zero_lt_one.trans_le hu
    by_cases active : 2 * U < log X
    · obtain ⟨big, _, fits⟩ := s.bounds X active
      rw [step full big fits active] at mem
      obtain ⟨z, hz, rem⟩ := List.mem_flatMap.mp mem
      obtain ⟨u, hu', rfl⟩ := List.mem_map.mp rem
      have bp : 0 < cut c U X := by linarith
      obtain ⟨vz, endpt⟩ := (valid_root full bp fits).leaf hz
      have aff := leaf_affine full bp fits hz
      have lo := s.lower active vz endpt
      have r1 := s.positive.trans lo
      have rp := zero_lt_one.trans_le r1
      obtain ⟨_, shrink, lt⟩ := vz.restart_shrink big endpt
      have drop := Jacobsthal.Return.Schedule.rank_drop
        ((one_le_div up).mpr (by linarith : U ≤ log X)) (div_pos rp up)
        (by rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right (by linarith) up.le)
      have dp : 0 < u.d := (Nat.zero_le _).trans_lt (terminal s vz.full lo hu').reduced
      let A := (1/c) * (1 + log (log X)) ^ (0.98 : ℝ)
      have an : 0 ≤ A := by unfold A; positivity
      have coeff : (1/c) * (1 + log (log z.restart)) ^ (0.98 : ℝ) ≤ A :=
        mul_le_mul_of_nonneg_left (rpow_le_rpow (add_nonneg zero_le_one (log_nonneg r1))
          (add_le_add le_rfl (log_le_log rp (by linarith))) (by norm_num)) (by positivity)
      have sub := (ih _ lt vz.full lo hu').trans
        (mul_le_mul_of_nonneg_right coeff (Nat.cast_nonneg _))
      change ((z.d * u.d).primeFactors.card : ℝ) ≤ _
      rw [Nat.primeFactors_mul vz.dpos.ne' dp.ne']
      calc
        _ ≤ (z.d.primeFactors.card : ℝ) + u.d.primeFactors.card := by
          exact_mod_cast card_union_le _ _
        _ ≤ A + A * (Jacobsthal.Return.Schedule.rank (log z.restart / U) : ℝ) :=
          add_le_add (round_factors hc hu active vz aff) sub
        _ = A * ((Jacobsthal.Return.Schedule.rank (log z.restart / U) : ℝ) + 1) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.succ_le_of_lt drop) an
    · rw [stop (le_of_not_gt active), List.mem_singleton] at mem
      subst t
      simp only [start, Nat.primeFactors_one, card_empty, Nat.cast_zero]
      positivity

end RootSieve.Signed.Window
