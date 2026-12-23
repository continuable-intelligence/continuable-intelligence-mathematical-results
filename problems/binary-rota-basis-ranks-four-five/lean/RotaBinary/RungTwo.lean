import RotaBinary.Bridge

/-!
# Property `R2`: a universal last basis over the field with two elements

Theorem A of Ercan (arXiv:2612.11136v1, "Rota's basis conjecture in dimension and characteristic p",
p. 1) reads: "Let p be prime and let V have dimension p over a field K of characteristic p. Given
p − 1 labelled bases, prescribe one entry in each of any number of these rows, in distinct output
columns. The rows admit a placement respecting every prescription in which the p columns span
hyperplanes with linearly independent normals. Every last basis, over K or any extension field,
can be matched to these columns to give p transversal bases."

Proved here, independently of the truth of `R2`:

* `exists_matching_of_normals`: the last sentence of Theorem A (independent normals accept every
  last basis), by `det (H * B) = det H * det B` and the Leibniz expansion;
* `vectorStatementAt_of_r2`: `R2 n` gives Rota's basis conjecture for `𝔽₂ⁿ⁺¹`;
* `r2_zero`: the subject `R2` is satisfiable (dimension one).
-/

set_option autoImplicit false

namespace RotaBinary

open Matrix Finset

/-- One dimension of `VectorStatement`. -/
def VectorStatementAt (n : ℕ) : Prop :=
  ∀ B : Fin n → Fin n → Fin n → ZMod 2, (∀ i, LinearIndependent (ZMod 2) (B i)) →
    ∃ σ : Fin n → Equiv.Perm (Fin n), ∀ j, LinearIndependent (ZMod 2) fun i => B i (σ i j)

theorem vectorStatement_iff_forall_at : VectorStatement ↔ ∀ n, VectorStatementAt n := Iff.rfl

/-- The `n + 1` rows `v 0, …, v (n - 1), x` of a square matrix. -/
def snocRows {n : ℕ} (v : Fin n → Fin (n + 1) → ZMod 2) (x : Fin (n + 1) → ZMod 2) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) (ZMod 2) :=
  Matrix.of (Fin.snoc (α := fun _ => Fin (n + 1) → ZMod 2) v x)

/-- The normal of the hyperplane spanned by `v 0, …, v (n - 1)`, in the coordinate dual basis:
coordinate `j` is the determinant with the coordinate vector `e j` as last row. -/
def normal {n : ℕ} (v : Fin n → Fin (n + 1) → ZMod 2) : Fin (n + 1) → ZMod 2 :=
  fun j => (snocRows v (Pi.single j 1)).det

/-- The minors of `(v; x)` along the last row do not depend on `x`. -/
theorem snocRows_submatrix_castSucc {n : ℕ} (v : Fin n → Fin (n + 1) → ZMod 2)
    (x y : Fin (n + 1) → ZMod 2) (f : Fin n → Fin (n + 1)) :
    (snocRows v x).submatrix Fin.castSucc f = (snocRows v y).submatrix Fin.castSucc f := by
  ext i j
  simp [snocRows]

/-- The determinant is linear in the last row: `det (v; x) = ∑ j, x j * det (v; e j)`. -/
theorem det_snocRows {n : ℕ} (v : Fin n → Fin (n + 1) → ZMod 2) (x : Fin (n + 1) → ZMod 2) :
    (snocRows v x).det = ∑ j, x j * normal v j := by
  unfold normal
  simp_rw [det_succ_row _ (Fin.last n), Fin.succAbove_last]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_eq_single k]
  · rw [snocRows_submatrix_castSucc v (Pi.single k 1) x]
    simp only [snocRows, of_apply, Fin.snoc_last, Pi.single_eq_same]
    ring
  · intro j _ hjk
    simp [snocRows, hjk]
  · simp

/-- Rows of a square matrix over `ZMod 2` are linearly independent exactly when its determinant is
nonzero. -/
theorem linearIndependent_iff_det_ne_zero {m : ℕ} (M : Matrix (Fin m) (Fin m) (ZMod 2)) :
    LinearIndependent (ZMod 2) (fun i => M i) ↔ M.det ≠ 0 := by
  have := Matrix.linearIndependent_rows_iff_isUnit (A := M)
  rw [Matrix.row] at this
  rw [this, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]

/-- The column normals of a placement `σ` of the rows `A 0, …, A (n - 1)` of a square of order
`n + 1`: the normal of column `c` is the normal of the hyperplane spanned by its `n` entries. -/
def columnNormal {n : ℕ} (A : Fin n → Fin (n + 1) → Fin (n + 1) → ZMod 2)
    (σ : Fin n → Equiv.Perm (Fin (n + 1))) (c : Fin (n + 1)) : Fin (n + 1) → ZMod 2 :=
  normal fun i => A i (σ i c)

/-- **Universal last basis** (the conclusion of Theorem A of Ercan, arXiv:2612.11136v1, p. 1, read
over `ZMod 2`): when the column normals of a placement are linearly independent, every last basis
`b` can be matched to the columns, `b (τ c)` completing column `c` to a basis. -/
theorem exists_matching_of_normals {n : ℕ} (A : Fin n → Fin (n + 1) → Fin (n + 1) → ZMod 2)
    (σ : Fin n → Equiv.Perm (Fin (n + 1)))
    (hH : LinearIndependent (ZMod 2) (columnNormal A σ))
    (b : Fin (n + 1) → Fin (n + 1) → ZMod 2) (hb : LinearIndependent (ZMod 2) b) :
    ∃ τ : Equiv.Perm (Fin (n + 1)), ∀ c,
      LinearIndependent (ZMod 2) (Fin.snoc (α := fun _ => Fin (n + 1) → ZMod 2)
        (fun i => A i (σ i c)) (b (τ c))) := by
  set H : Matrix (Fin (n + 1)) (Fin (n + 1)) (ZMod 2) := Matrix.of (columnNormal A σ) with hHdef
  set Bm : Matrix (Fin (n + 1)) (Fin (n + 1)) (ZMod 2) := Matrix.of fun j k => b k j with hBdef
  have hHdet : H.det ≠ 0 := (linearIndependent_iff_det_ne_zero H).1 hH
  have hBdet : Bm.det ≠ 0 := by
    rw [← Matrix.det_transpose]
    exact (linearIndependent_iff_det_ne_zero Bmᵀ).1 hb
  have hentry : ∀ c k, (H * Bm) c k = (snocRows (fun i => A i (σ i c)) (b k)).det := by
    intro c k
    rw [det_snocRows, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [hHdef, hBdef, columnNormal, mul_comm]
  have hprod : (H * Bm).det ≠ 0 := by
    rw [Matrix.det_mul]; exact mul_ne_zero hHdet hBdet
  rw [← Matrix.det_transpose, Matrix.det_apply] at hprod
  obtain ⟨τ, -, hτ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hprod
  refine ⟨τ, fun c => ?_⟩
  have hc : (H * Bm) c (τ c) ≠ 0 := by
    intro h0
    apply hτ
    rw [Units.smul_def]
    refine smul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ c) ?_)
    simpa [Matrix.transpose_apply] using h0
  rw [hentry] at hc
  exact (linearIndependent_iff_det_ne_zero _).2 hc

/-- **Property `R2`, the formula** (characteristic-two reading of Theorem A of Ercan,
arXiv:2612.11136v1, p. 1, lines 38-44 of the text copy): in dimension `n + 1` over the field with
two elements, given `n` labelled bases `A 0, …, A (n - 1)` and prescriptions `pre i = some (k, c)`
("the entry with label `k` of row `i` goes to output column `c`") in any number of rows, in distinct
output columns, the rows admit a placement `σ` (row `i` puts `A i (σ i c)` in column `c`) respecting
every prescription in which the `n + 1` columns span hyperplanes with linearly independent normals.
-/
def R2 (n : ℕ) : Prop :=
  ∀ A : Fin n → Fin (n + 1) → Fin (n + 1) → ZMod 2, (∀ i, LinearIndependent (ZMod 2) (A i)) →
    ∀ pre : Fin n → Option (Fin (n + 1) × Fin (n + 1)),
      (∀ i i' p p', pre i = some p → pre i' = some p' → p.2 = p'.2 → i = i') →
        ∃ σ : Fin n → Equiv.Perm (Fin (n + 1)), (∀ i p, pre i = some p → σ i p.2 = p.1) ∧
          LinearIndependent (ZMod 2) (columnNormal A σ)

/-- Property `R2` in dimension `2 ^ e`. -/
def R2Pow (e : ℕ) : Prop := R2 (2 ^ e - 1)

/-- **Reduction** (Ercan's deduction of Rota's basis conjecture from Theorem A, read over
`ZMod 2`): property `R2` in dimension `n + 1` gives Rota's basis conjecture for `𝔽₂ⁿ⁺¹`. Only the
empty prescription is used. -/
theorem vectorStatementAt_of_r2 {n : ℕ} (h : R2 n) : VectorStatementAt (n + 1) := by
  intro B hB
  obtain ⟨σ, -, hσ⟩ := h (fun i => B i.castSucc) (fun i => hB _) (fun _ => none)
    (fun _ _ _ _ h1 => by simp at h1)
  obtain ⟨τ, hτ⟩ := exists_matching_of_normals _ σ hσ (B (Fin.last n)) (hB _)
  refine ⟨Fin.snoc (α := fun _ => Equiv.Perm (Fin (n + 1))) σ τ, fun j => ?_⟩
  convert hτ j using 1
  funext i
  induction i using Fin.lastCases with
  | last => simp
  | cast i => simp

/-- Property `R2` in dimension `2 ^ e` gives Rota's basis conjecture for `𝔽₂^(2^e)`. -/
theorem vectorStatementAt_of_r2Pow {e : ℕ} (h : R2Pow e) : VectorStatementAt (2 ^ e) := by
  have := vectorStatementAt_of_r2 h
  rwa [Nat.sub_add_cancel (Nat.one_le_two_pow)] at this

/-- Satisfiability of the subject of the reduction: property `R2` holds in dimension one (no rows;
the single column is empty and its normal is the coordinate functional). -/
theorem r2_zero : R2 0 := by
  intro A _ pre _
  refine ⟨fun i => i.elim0, fun i => i.elim0, ?_⟩
  refine (linearIndependent_iff_det_ne_zero (Matrix.of (columnNormal A _))).2 ?_
  change (Matrix.of (columnNormal A _) : Matrix (Fin 1) (Fin 1) (ZMod 2)).det ≠ 0
  rw [Matrix.det_fin_one, of_apply, columnNormal, normal]
  change (Matrix.of _ : Matrix (Fin 1) (Fin 1) (ZMod 2)).det ≠ 0
  rw [Matrix.det_fin_one, of_apply]
  rw [show (0 : Fin 1) = Fin.last 0 from rfl, Fin.snoc_last]
  simp

end RotaBinary
