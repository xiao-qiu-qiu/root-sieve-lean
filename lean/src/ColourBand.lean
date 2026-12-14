import TransferError

namespace RootSieve
open Filter Real Finset Polynomial
open scoped Topology

def DenseChoices (f : ℤ[X]) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ L : ℝ in atTop, δ ≤
    ∑ q ∈ (Signed.band (0.25 * L) (0.26 * L)).filter (fun q => 2 ≤ (rootsAt f q).card),
      1 / (q : ℝ)

theorem labelled_band {f : ℤ[X]} (hf : NoFixedPrime f)
    (q1 : BandQ1 (fun p => (rootsAt f p).card)) {a c : ℝ} (ha : 0 < a) (hac : a < c) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ L : ℝ in atTop, δ ≤
      ∑ p ∈ (Signed.band (a * L) (c * L)).filter (fun p => 1 ≤ (rootsAt f p).card),
        1 / (p : ℝ) := by
  obtain ⟨C, hc, est⟩ := band_mass _ f.natDegree (fun _ hp => (local_bounds hf hp).1) q1 1
  have gap := sub_pos.mpr (log_lt_log ha hac)
  have grow : Tendsto (fun L : ℝ => a * L) atTop atTop := tendsto_id.const_mul_atTop ha
  have deg : 0 < (f.natDegree : ℝ) + 1 := by positivity
  refine ⟨((log c - log a) / 2) / (f.natDegree + 1 : ℝ), by positivity, ?_⟩
  filter_upwards [grow.eventually est, eventually_gt_atTop (0 : ℝ),
    grow.eventually_ge_atTop (C / ((log c - log a) / 2))] with L mass hl high
  have error : C / (a * L) ≤ (log c - log a) / 2 := by
    rw [div_le_iff₀ (by positivity), mul_comm]
    exact (div_le_iff₀ (by positivity)).mp high
  have h := (abs_le.mp (mass (c * L) (mul_le_mul_of_nonneg_right hac.le hl.le))).1
  rw [← Signed.band_eq, pow_one, log_mul (ha.trans hac).ne' hl.ne', log_mul ha.ne' hl.ne'] at h
  rw [div_le_iff₀ deg, mul_comm, mul_sum, sum_filter]
  refine le_trans (by linarith only [h, error] :
    (log c - log a) / 2 ≤ ∑ p ∈ Signed.band (a*L) (c*L), ((rootsAt f p).card : ℝ) / p) ?_
  apply sum_le_sum
  intro p hp
  split
  · rw [← mul_div_assoc, mul_one]
    exact div_le_div_of_nonneg_right ((Nat.cast_le.mpr (local_bounds hf
      (Signed.mem_band.mp hp).1).1).trans (le_add_of_nonneg_right zero_le_one)) (Nat.cast_nonneg _)
  · rename_i empty
    simp [show (rootsAt f p).card = 0 by omega]

/-- Each unit log interval contributes at least δ/(8L) under (D). -/
private theorem colour_step {A B : Finset ℕ} {δ L x y : ℝ}
    (hδ : 0 < δ) (hL : 0 < L) (hy : 0 < y) (hxy : 2 * x ≤ y) (hlog : log y ≤ L)
    (sub : A ⊆ B) (hp : ∀ p ∈ B, 0 < (p : ℝ) ∧ (p : ℝ) ≤ y)
    (lo : ∑ p ∈ A, log (p : ℝ) ≤ 5 * δ / 4 * x)
    (hi : 3 * δ / 4 * y ≤ ∑ p ∈ B, log (p : ℝ)) :
    δ / 8 ≤ L * ((∑ p ∈ B, 1 / (p : ℝ)) - ∑ p ∈ A, 1 / (p : ℝ)) := by
  apply le_of_mul_le_mul_left _ hy
  rw [← sum_sdiff_eq_sub sub, ← mul_assoc, mul_sum]
  calc
    _ ≤ ∑ p ∈ B \ A, log (p : ℝ) := by
      rw [sum_sdiff_eq_sub sub]
      linarith only [lo, hi, mul_le_mul_of_nonneg_left hxy hδ.le]
    _ ≤ _ := by
      apply sum_le_sum
      intro p hm
      obtain ⟨pos, py⟩ := hp p (mem_sdiff.mp hm).1
      refine ((log_le_log pos py).trans hlog).trans ?_
      rw [← mul_div_assoc, mul_one, le_div_iff₀ pos, mul_comm L]
      exact mul_le_mul_of_nonneg_right py hL.le

theorem dense_of_density {f : ℤ[X]}
    (density : ∃ δ : ℝ, 0 < δ ∧ Tendsto (fun x : ℝ =>
      (∑ p ∈ Nat.primesLE ⌊x⌋₊ with 2 ≤ (rootsAt f p).card, log p) / x) atTop (𝓝 δ)) :
    DenseChoices f := by
  obtain ⟨δ, hd, lim⟩ := density
  obtain ⟨X, hX⟩ := eventually_atTop.mp
    ((lim.eventually_const_lt (show 3 * δ / 4 < δ by linarith)).and
      (lim.eventually_lt_const (show δ < 5 * δ / 4 by linarith)))
  refine ⟨δ / 3200, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (400 : ℝ), eventually_ge_atTop (4 * X)] with L hl hx
  have lp : 0 < L := by linarith
  let n := ⌊L / 200⌋₊
  let y (i : ℕ) := exp (0.25 * L + i)
  let P (i : ℕ) := (Nat.primesLE ⌊y i⌋₊).filter (fun p => 2 ≤ (rootsAt f p).card)
  let R (i : ℕ) := ∑ p ∈ P i, 1 / (p : ℝ)
  have yp (i : ℕ) : 0 < y i := exp_pos _
  have large (i : ℕ) : X ≤ y i := by
    unfold y
    linarith [add_one_le_exp (0.25 * L + i), Nat.cast_nonneg (α := ℝ) i]
  have mono : Monotone P := fun _ _ le => filter_subset_filter _ (Nat.primesLE_mono
    (Nat.floor_mono (exp_le_exp.mpr (add_le_add_right (Nat.cast_le.mpr le) _))))
  have top : 0.25 * L + (n : ℝ) < 0.26 * L := by
    unfold n
    linarith [Nat.floor_le (show 0 ≤ L / 200 by positivity)]
  have step : ∀ i ∈ range n, δ / 8 ≤ L * (R (i + 1) - R i) := by
    intro i hi
    have growth : 2 * y i ≤ y (i+1) := by
      unfold y
      rw [Nat.cast_add, Nat.cast_one, ← add_assoc, exp_add (0.25 * L + i), mul_comm 2]
      exact mul_le_mul_of_nonneg_left (by linarith [add_one_le_exp 1]) (exp_pos _).le
    have logle : log (y (i+1)) ≤ L := by
      unfold y
      rw [log_exp]
      have := (Nat.cast_le.mpr (mem_range.mp hi) : ((i + 1 : ℕ) : ℝ) ≤ n)
      linarith
    apply colour_step hd lp (yp _) growth logle (mono (Nat.le_succ i))
    · intro p hp
      have mem := (mem_filter.mp hp).1
      exact ⟨by exact_mod_cast (Nat.prime_of_mem_primesLE mem).pos,
        (Nat.le_floor_iff (yp _).le).mp (Nat.le_of_mem_primesLE mem)⟩
    · exact ((div_lt_iff₀ (yp i)).mp (hX _ (large i)).2).le
    · exact ((lt_div_iff₀ (yp (i+1))).mp (hX _ (large (i+1))).1).le
  have total := sum_le_sum step
  rw [sum_const, card_range, nsmul_eq_mul, ← mul_sum, sum_range_sub R] at total
  have hn : L / 400 ≤ (n : ℝ) := by
    unfold n
    linarith [Nat.lt_floor_add_one (L / 200)]
  calc
    _ ≤ R n - R 0 := by
      apply le_of_mul_le_mul_left _ lp
      exact le_trans (by linarith only [mul_le_mul_of_nonneg_right hn hd.le]) total
    _ = ∑ p ∈ P n \ P 0, 1 / (p : ℝ) := (sum_sdiff_eq_sub (mono (Nat.zero_le n))).symm
    _ ≤ _ := by
      apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => by positivity)
      intro p hp
      obtain ⟨hin, hout⟩ := mem_sdiff.mp hp
      obtain ⟨mem, good⟩ := mem_filter.mp hin
      have prime := Nat.prime_of_mem_primesLE mem
      have pp : 0 < (p : ℝ) := by exact_mod_cast prime.pos
      refine mem_filter.mpr ⟨Signed.mem_band.mpr ⟨prime, ?_, ?_⟩, good⟩
      · rw [le_log_iff_exp_le pp]
        by_contra! lt
        exact hout (mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨Nat.le_floor
          (by simpa [y] using lt.le), prime⟩, good⟩)
      · rw [log_lt_iff_lt_exp pp]
        exact ((Nat.le_floor_iff (yp n).le).mp (Nat.le_of_mem_primesLE mem)).trans_lt
          (exp_lt_exp.mpr top)

theorem quadratic_dense : DenseChoices (X ^ 2 + 1) :=
  dense_of_density ⟨1/2, by norm_num, quadratic_density⟩

end RootSieve
