import ReturnNode

open scoped Classical
noncomputable section
namespace RootSieve.Signed.Node
open Real Finset Polynomial

/-- A live node with no admissible pair contributes no returns. -/
def leaves (b : ℝ) (n : Node) : List Node :=
  if n.stopped then [n] else
    (band b n.v).attach.toList.flatMap fun p =>
      (n.R p.val).toList.flatMap fun x => leaves b (n.next p.val x)
termination_by n.rank
decreasing_by exact rank_drop p.property x

def mass (X : ℕ) (n : Node) : ℝ := 1 / ((n.d : ℝ) * (n.h / log X) ^ 2)

def total (X : ℕ) (b : ℝ) (n : Node) (pay : Node → ℝ) : ℝ :=
  ((leaves b n).map fun z => mass X z * pay z).sum

def row (b : ℝ) (n : Node) (pay : Node → ℝ) : ℝ :=
  ∑ p ∈ band b n.v, ∑ x ∈ n.R p, weight n.h p * pay (n.next p x)

variable {f : ℤ[X]} {X : ℕ} {b : ℝ} {n : Node}

theorem Valid.leaf {z : Node} (valid : Valid f X b n) (mem : z ∈ leaves b n) :
    Valid f X b z ∧ z.stopped := by
  induction n using (measure rank).wf.induction with
  | h n ih =>
    rw [leaves] at mem
    split at mem
    · rw [List.mem_singleton] at mem
      subst z
      exact ⟨valid, by assumption⟩
    · rename_i active
      obtain ⟨p, _, inside⟩ := List.mem_flatMap.mp mem
      obtain ⟨x, _, hz⟩ := List.mem_flatMap.mp inside
      exact ih _ (rank_drop p.property x) (valid.next active p.property x) hz

theorem mass_nonneg (X : ℕ) (n : Node) : 0 ≤ mass X n := by
  unfold mass
  positivity

theorem mass_root (R : Table) (pos : 0 < log X) : mass X (root X R) = 1 := by
  simp [mass, root, pos.ne']

theorem mass_next (valid : Valid f X b n) (p : ℕ) (x : ZMod p) :
    mass X (n.next p x) = mass X n * weight n.h p := by
  have hp := (valid.bpos.trans_le valid.bv).trans_le valid.vh
  have xp := hp.trans_le valid.height_le
  have dp : 0 < n.d := (Nat.zero_le _).trans_lt valid.reduced
  simp only [mass, next, weight, Nat.cast_mul]
  by_cases zero : p = 0
  · simp [zero]
  by_cases short : n.h - log p = 0
  · simp [short]
  field_simp

private theorem flatten {α : Type} (l : List α) (g : α → List Node) (pay : Node → ℝ) :
    ((l.flatMap g).map pay).sum = (l.map fun j => ((g j).map pay).sum).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [ih]

theorem total_step (X : ℕ) (b : ℝ) (pay : Node → ℝ) (active : ¬n.stopped) :
    total X b n pay = ∑ p ∈ band b n.v, ∑ x ∈ n.R p, total X b (n.next p x) pay := by
  unfold total
  rw [leaves, ite_eq_right active, flatten, Finset.sum_map_toList]
  rw [← sum_attach (band b n.v) (fun p => ∑ x ∈ n.R p,
    ((leaves b (n.next p x)).map fun z => mass X z * pay z).sum)]
  exact sum_congr rfl fun p _ => by rw [flatten, Finset.sum_map_toList]

theorem total_neg (X : ℕ) (b : ℝ) (n : Node) (pay : Node → ℝ) :
    total X b n (fun z => -pay z) = -total X b n pay := by
  unfold total
  induction leaves b n with
  | nil => simp
  | cons z zs ih =>
    rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, ih, mul_neg, neg_add]

theorem row_add (b : ℝ) (n : Node) (g k : Node → ℝ) :
    row b n (fun z => g z + k z) = row b n g + row b n k := by
  simp only [row, mul_add, sum_add_distrib]

theorem row_scale (b : ℝ) (n : Node) (c : ℝ) (g : Node → ℝ) :
    row b n (fun z => c * g z) = c * row b n g := by
  simp only [row, mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm ..

theorem total_bound {pay potential : Node → ℝ} (valid : Valid f X b n)
    (terminal : ∀ z : Node, Valid f X b z → z.stopped → pay z ≤ potential z)
    (step : ∀ z : Node, Valid f X b z → ¬z.stopped → row b z potential ≤ potential z) :
    total X b n pay ≤ mass X n * potential n := by
  induction n using (measure rank).wf.induction with
  | h n ih =>
    by_cases stop : n.stopped
    · rw [total, leaves, ite_eq_left stop, List.map_singleton, List.sum_singleton]
      exact mul_le_mul_of_nonneg_left (terminal n valid stop) (mass_nonneg _ _)
    rw [total_step _ _ _ stop]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (step n valid stop) (mass_nonneg _ _))
    rw [row, mul_sum]
    refine sum_le_sum fun p mem => ?_
    rw [mul_sum]
    refine sum_le_sum fun x _ => ?_
    rw [← mul_assoc, ← mass_next valid]
    exact ih _ (rank_drop mem x) (valid.next stop mem x)

end RootSieve.Signed.Node
