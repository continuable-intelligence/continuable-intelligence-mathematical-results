import BorderedHornSix.Sanity

/-!
# Symmetry: rotations of the border

`K_n^{(r)}` and `COP_n` are invariant under a simultaneous permutation of rows and columns
(`parrilo_submatrix`, `copositive_submatrix`: rename the variables). The Horn matrix is
circulant (`horn_add`), so rotating the border `b ↦ b (· + c)` is the simultaneous permutation
`rot6 c` of the bordered matrix (`borderedHorn_rot`), and both cones are invariant under it
(`borderedHorn_rot_mem_parrilo`, `borderedHorn_rot_mem_copositive`).
-/

set_option autoImplicit false

namespace BorderedHornSix

open MvPolynomial Matrix

theorem isSumSq_map {R S : Type*} [CommSemiring R] [CommSemiring S] (f : R →+* S) {s : R}
    (h : IsSumSq s) : IsSumSq (f s) := by
  induction h with
  | zero => simp
  | sq_add a _ ih => rw [map_add, map_mul]; exact IsSumSq.sq_add _ ih

theorem rename_sqNorm {n : ℕ} (e : Equiv.Perm (Fin n)) : rename e (sqNorm n) = sqNorm n := by
  simp only [sqNorm, map_sum, map_pow, rename_X]
  exact Equiv.sum_comp e (fun i => (X i : MvPolynomial (Fin n) ℝ) ^ 2)

theorem rename_biquadratic {n : ℕ} (e : Equiv.Perm (Fin n)) (M : Matrix (Fin n) (Fin n) ℝ) :
    rename e (biquadratic M) = biquadratic (M.submatrix e.symm e.symm) := by
  simp only [biquadratic, map_sum, map_mul, map_pow, rename_X, rename_C, submatrix_apply]
  rw [← Equiv.sum_comp e.symm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Equiv.sum_comp e.symm]
  simp

theorem parrilo_submatrix {n r : ℕ} (e : Equiv.Perm (Fin n)) {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M ∈ parrilo n r) : M.submatrix e e ∈ parrilo n r := by
  refine ⟨hM.1.submatrix e, ?_⟩
  have h := isSumSq_map (rename e.symm).toRingHom hM.2
  simpa [rename_sqNorm, rename_biquadratic] using h

theorem copositive_submatrix {n : ℕ} (e : Equiv.Perm (Fin n)) {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M ∈ copositive n) : M.submatrix e e ∈ copositive n := by
  refine ⟨hM.1.submatrix e, fun x hx => ?_⟩
  have h := hM.2 (x ∘ e.symm) fun i => hx _
  rw [submatrix_mulVec_equiv, ← comp_equiv_symm_dotProduct]
  exact h

/-- The rotation `i ↦ i + c` of the first five coordinates, fixing the last. -/
def rot6 (c : Fin 5) : Equiv.Perm (Fin 6) where
  toFun := Fin.lastCases (Fin.last 5) fun j => Fin.castSucc (j + c)
  invFun := Fin.lastCases (Fin.last 5) fun j => Fin.castSucc (j - c)
  left_inv i := by
    induction i using Fin.lastCases with
    | last => simp only [Fin.lastCases_last]
    | cast j => simp only [Fin.lastCases_castSucc, add_sub_cancel_right]
  right_inv i := by
    induction i using Fin.lastCases with
    | last => simp only [Fin.lastCases_last]
    | cast j => simp only [Fin.lastCases_castSucc, sub_add_cancel]

theorem rot6_last (c : Fin 5) : rot6 c (Fin.last 5) = Fin.last 5 := by
  simp only [rot6, Equiv.coe_fn_mk, Fin.lastCases_last]

theorem rot6_castSucc (c i : Fin 5) : rot6 c (Fin.castSucc i) = Fin.castSucc (i + c) := by
  simp only [rot6, Equiv.coe_fn_mk, Fin.lastCases_castSucc]

/-- The Horn matrix is circulant: its entries depend on `j - i` only. The proof reads the fixed
`5 × 5` table of `horn` entry by entry (`fin_cases`); no family of growing size is checked. -/
theorem horn_eq (i j : Fin 5) : horn i j = ![1, 1, -1, -1, 1] (j - i) := by
  fin_cases i <;> fin_cases j <;> simp [horn]

theorem horn_add (c i j : Fin 5) : horn (i + c) (j + c) = horn i j := by
  rw [horn_eq, horn_eq, add_sub_add_right_eq_sub]

theorem borderedHorn_rot (b : Fin 5 → ℝ) (c : Fin 5) :
    borderedHorn (fun j => b (j + c)) = (borderedHorn b).submatrix (rot6 c) (rot6 c) := by
  ext i j
  induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
    simp only [submatrix_apply, rot6_last, rot6_castSucc] <;>
    simp [borderedHorn_castSucc, borderedHorn_last, borderedHorn_diag, horn_add]

theorem borderedHorn_rot_mem_parrilo {r : ℕ} {b : Fin 5 → ℝ} (c : Fin 5)
    (h : borderedHorn b ∈ parrilo 6 r) : borderedHorn (fun j => b (j + c)) ∈ parrilo 6 r := by
  rw [borderedHorn_rot]; exact parrilo_submatrix _ h

theorem borderedHorn_rot_mem_copositive {b : Fin 5 → ℝ} (c : Fin 5)
    (h : borderedHorn b ∈ copositive 6) : borderedHorn (fun j => b (j + c)) ∈ copositive 6 := by
  rw [borderedHorn_rot]; exact copositive_submatrix _ h

end BorderedHornSix
