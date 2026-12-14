import ReturnRow
import JacobsthalDecay

namespace RootSieve.Signed
open Real Finset Polynomial Filter

/-- Real-parameter version of the noise estimate in JacobsthalLocal. -/
theorem noise_bound {b h v : ℝ} (i : Bool) (bp : 0 < b) (bv : b ≤ v) (vh : 2 * v ≤ h) :
    exp (-1.01 * (h/b)) ≤ 36000000 * budget i b h v := by
  have vp := bp.trans_le bv
  have hp : 0 < h := by linarith
  have bounds := Jacobsthal.Tilt.decay_bounds ((le_div_iff₀ vp).mpr vh)
    (div_le_div_of_nonneg_left hp.le bp bv)
  have selected : (h/b) ^ (1.04 : ℝ) * exp (-1.01 * (h/b)) ≤
      36000000 * envelope i (h/v) := by
    cases i
    · exact bounds.2
    · exact bounds.1
  have paid := mul_le_mul_of_nonneg_left selected
    (show 0 ≤ (b/h) ^ (1.04 : ℝ) by positivity)
  rw [← mul_assoc, ← Real.mul_rpow (by positivity) (by positivity),
    div_mul_div_cancel₀ hp.ne', div_self bp.ne', Real.one_rpow, one_mul, mul_left_comm] at paid
  exact paid

theorem reserve_row {f : ℤ[X]} (hf : NoFixedPrime f) (q1 : BandQ1 (fun p => (rootsAt f p).card))
    (L M : ℝ) (hl : 0 ≤ L) (hm : 0 ≤ M) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ h : ℝ in atTop, ∀ (R : Table) (i : Bool) (b v : ℝ),
      Full f R → bottom h ≤ b → b ≤ v → (if i then 3 else 2 : ℝ) * v ≤ h →
      L * exp (-1.01 * (h/b)) + (∑ p ∈ band b v, (R p).card * (weight h p *
        (if i = true ∨ 3 < (h - log p) / log p then C * budget (!i) b (h - log p) (log p)
         else M * (b / (h - log p)) ^ (1.04 : ℝ)))) ≤ C * budget i b h v := by
  obtain ⟨A, ha, charge⟩ := return_charge hf q1
  let C := 2000 * (36000000 * L + A * M + 1)
  have hc : 0 < C := by unfold C; positivity
  refine ⟨C, hc, ?_⟩
  filter_upwards [bottom_square, return_row hf q1, charge] with h hb live stop R i b v full bu bv vh
  have bp := hb.1.trans_le bu
  have vp := bp.trans_le bv
  have margin : 2 * v ≤ h := by split_ifs at vh <;> linarith
  have hp : 0 < h := by linarith
  have paid := mul_le_mul_of_nonneg_left (noise_bound i bp bv margin) hl
  have cont := mul_le_mul_of_nonneg_left (live R i b v full bu bv vh) hc.le
  have ret := mul_le_mul_of_nonneg_left (stop R i b v full bu bv vh) hm
  have nonneg : 0 ≤ budget i b h v :=
    mul_nonneg (by positivity) (envelope_pos _ _).le
  let active (p : ℕ) := i = true ∨ 3 < (h - log p) / log p
  rw [← sum_filter_add_sum_filter_not (band b v) active]
  refine (add_le_add paid (add_le_add (le_trans ?_ cont) (le_trans ?_ ret))).trans ?_
  · rw [mul_sum]
    apply sum_le_sum
    intro p hmem
    rw [ite_eq_left (mem_filter.mp hmem).2]
    exact le_of_eq (by ring)
  · rw [mul_sum]
    apply sum_le_sum
    intro p hmem
    rw [ite_eq_right (mem_filter.mp hmem).2]
    exact le_of_eq (by ring)
  · unfold C
    linarith only [nonneg]

end RootSieve.Signed
