import RotaBinary.PlaneChoice

/-!
# Property `R2` in dimension four on the shared-plane stratum

`r2'_three_of_plane`: if two vectors of the second labelled basis lie in the plane spanned by two
vectors of the first one, three labelled bases of `𝔽₂⁴` admit a placement with independent column
normals (the conclusion of `R2' 3` on this stratum). `r2'_three_of_plane_rows` takes any two of
the three rows.

Transport (as in `r2'_three_of_split`): the frame is read in the coordinates `P` of the first
basis, so the shared plane is `U = span (e 0, e 1)` and the first row is the coordinate basis;
`exists_split_match` with the coordinate basis matches the two `U`-vectors of the second row with
`e 0`, `e 1` and orders its other two vectors `y`, `y'` with `y 3 = 1`, `y' 2 = 1` (transverse
pairing); `exU` orders the third row; `uFrame_good` gives independent normals.
-/

set_option autoImplicit false

namespace RotaBinary

open Matrix

/-- Two vectors of `U` first: the determinant is one Laplace term. -/
theorem det_two_inU (m : Fin 4 → Fin 4 → ZMod 2) (h0 : InU (m 0)) (h1 : InU (m 1)) :
    (Matrix.of m).det = d01 (m 0) (m 1) * d23 (m 2) (m 3) := by
  rw [det_laplace_four]
  simp only [d01, d23, h0.1, h0.2, h1.1, h1.2]
  ring

/-- A nonzero element of `𝔽₂` is `1`. -/
theorem zmod_two_eq_one (x : ZMod 2) (hx : x ≠ 0) : x = 1 := by
  fin_cases x
  · exact absurd rfl hx
  · rfl

/-- **Property `R2` in dimension four on the shared-plane stratum**, in the coordinates `P` of the
first basis: `P` sends the first basis (ordered by `α`) to the coordinate basis, and two vectors of
the second basis (the first two in the order `β`) to `U`. -/
theorem r2'_three_of_plane_coord (A : Fin 3 → Fin (3 + 1) → Fin (3 + 1) → ZMod 2)
    (hA : ∀ i, LinearIndependent (ZMod 2) (A i)) (P : Matrix (Fin 4) (Fin 4) (ZMod 2))
    (hP : P.det ≠ 0) (α β : Equiv.Perm (Fin 4))
    (hα : ∀ k, P *ᵥ A 0 (α k) = Pi.single k 1)
    (hβ0 : InU (P *ᵥ A 1 (β 0))) (hβ1 : InU (P *ᵥ A 1 (β 1))) :
    ∃ σ : Fin 3 → Equiv.Perm (Fin (3 + 1)), LinearIndependent (ZMod 2) (columnNormal A σ) := by
  have hmove : ∀ (i : Fin 3) (γ : Equiv.Perm (Fin 4)),
      (Matrix.of fun k => P *ᵥ A i (γ k)).det ≠ 0 := by
    intro i γ
    have h1 : (colMat fun k => P *ᵥ A i (γ k)).det ≠ 0 := by
      rw [colMat_mulVec_left (v := fun k => A i (γ k)), det_mul]
      exact mul_ne_zero hP (det_colMat_ne_zero ((hA i).comp γ γ.injective))
    rwa [colMat, ← det_transpose] at h1
  have hb := hmove 1 β
  rw [det_two_inU _ hβ0 hβ1] at hb
  have he01 : d01 (Pi.single (0 : Fin 4) (1 : ZMod 2)) (Pi.single 1 1) ≠ 0 := by simp [d01]
  have he23 : d23 (Pi.single (2 : Fin 4) (1 : ZMod 2)) (Pi.single 3 1) ≠ 0 := by simp [d23]
  obtain ⟨τ, t0, t1, -, -, m0, m1, m2, m3⟩ :=
    exists_split_match (fun k => Pi.single k 1) (fun k => P *ᵥ A 1 (β k)) he01 he23
      (left_ne_zero_of_mul hb) (right_ne_zero_of_mul hb)
  have hbU : ∀ y : Fin 4, (y = 0 ∨ y = 1) → InU (P *ᵥ A 1 (β y)) := by
    rintro y (rfl | rfl)
    exacts [hβ0, hβ1]
  have hy : (P *ᵥ A 1 (β (τ 2))) 3 = 1 := zmod_two_eq_one _ (by simpa [d23] using m2)
  have hy' : (P *ᵥ A 1 (β (τ 3))) 2 = 1 := zmod_two_eq_one _ (by simpa [d23] using m3)
  obtain ⟨ρ, hρ1, hρ2⟩ := exU (fun k => P *ᵥ A 2 k) (hmove 2 1) _ _ hy hy'
  refine ⟨![α, β * τ, ρ], linearIndependent_columnNormal_of_mulVec A _ P hP ?_⟩
  have hx : ∀ k, InU (Pi.single k (1 : ZMod 2)) → InU (P *ᵥ A 0 (α k)) := by
    intro k hk
    rw [hα k]
    exact hk
  exact uFrame_good _ _ (hx 0 (by simp [InU])) (hx 1 (by simp [InU])) (hbU _ t0) (hbU _ t1)
    (by simpa [hα] using m0) (by simpa [hα] using m1) (hα 2) (hα 3) hy hy' hρ1 hρ2

/-- `P`-coordinates of a vector of the plane of two vectors sent to `e 0`, `e 1` lie in `U`. -/
theorem inU_of_mem_span (P : Matrix (Fin 4) (Fin 4) (ZMod 2)) (a b x : Fin 4 → ZMod 2)
    (ha : P *ᵥ a = Pi.single 0 1) (hb : P *ᵥ b = Pi.single 1 1)
    (hx : x ∈ Submodule.span (ZMod 2) {a, b}) : InU (P *ᵥ x) := by
  obtain ⟨c0, c1, rfl⟩ := Submodule.mem_span_pair.1 hx
  rw [mulVec_add, mulVec_smul, mulVec_smul, ha, hb]
  simp [InU]

/-- **Property `R2` in dimension four on the shared-plane stratum.** If two vectors of the second
labelled basis lie in the plane spanned by two vectors of the first one, a placement with linearly
independent column normals exists. -/
theorem r2'_three_of_plane (A : Fin 3 → Fin (3 + 1) → Fin (3 + 1) → ZMod 2)
    (hA : ∀ i, LinearIndependent (ZMod 2) (A i)) (α β : Equiv.Perm (Fin 4))
    (h0 : A 1 (β 0) ∈ Submodule.span (ZMod 2) {A 0 (α 0), A 0 (α 1)})
    (h1 : A 1 (β 1) ∈ Submodule.span (ZMod 2) {A 0 (α 0), A 0 (α 1)}) :
    ∃ σ : Fin 3 → Equiv.Perm (Fin (3 + 1)), LinearIndependent (ZMod 2) (columnNormal A σ) := by
  set M := colMat fun k => A 0 (α k) with hMdef
  have hM : M.det ≠ 0 := det_colMat_ne_zero ((hA 0).comp α α.injective)
  have hPM : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M (isUnit_iff_ne_zero.2 hM)
  have hP : (M⁻¹).det ≠ 0 := by
    have h := congrArg Matrix.det hPM
    rw [det_mul, det_one] at h
    exact left_ne_zero_of_mul_eq_one h
  have hα : ∀ k, M⁻¹ *ᵥ A 0 (α k) = Pi.single k 1 := by
    intro k
    rw [← colMat_mulVec_single (fun k => A 0 (α k)) k, mulVec_mulVec, ← hMdef, hPM, one_mulVec]
  exact r2'_three_of_plane_coord A hA M⁻¹ hP α β hα
    (inU_of_mem_span _ _ _ _ (hα 0) (hα 1) h0) (inU_of_mem_span _ _ _ _ (hα 0) (hα 1) h1)

/-- The stratum for any two of the three rows, named by a permutation `π` of the rows. -/
theorem r2'_three_of_plane_rows (A : Fin 3 → Fin (3 + 1) → Fin (3 + 1) → ZMod 2)
    (hA : ∀ i, LinearIndependent (ZMod 2) (A i)) (π : Equiv.Perm (Fin 3))
    (α β : Equiv.Perm (Fin 4))
    (h0 : A (π 1) (β 0) ∈ Submodule.span (ZMod 2) {A (π 0) (α 0), A (π 0) (α 1)})
    (h1 : A (π 1) (β 1) ∈ Submodule.span (ZMod 2) {A (π 0) (α 0), A (π 0) (α 1)}) :
    ∃ σ : Fin 3 → Equiv.Perm (Fin (3 + 1)), LinearIndependent (ZMod 2) (columnNormal A σ) :=
  exists_columnNormal_of_perm_rows A π
    (r2'_three_of_plane (fun i => A (π i)) (fun _ => hA _) α β h0 h1)

/-- Satisfiability of the stratum hypotheses of `r2'_three_of_plane`: the coordinate basis three
times (the hypotheses with the identity orderings `α = β = 1`). -/
theorem plane_witness :
    ∃ A : Fin 3 → Fin (3 + 1) → Fin (3 + 1) → ZMod 2,
      (∀ i, LinearIndependent (ZMod 2) (A i)) ∧
        A 1 0 ∈ Submodule.span (ZMod 2) {A 0 0, A 0 1} ∧
          A 1 1 ∈ Submodule.span (ZMod 2) {A 0 0, A 0 1} := by
  refine ⟨fun _ k => Pi.single k 1, fun _ => ?_, ?_, ?_⟩
  · convert (Pi.basisFun (ZMod 2) (Fin (3 + 1))).linearIndependent using 1
    funext k
    simp
  · exact Submodule.subset_span (by simp)
  · exact Submodule.subset_span (by simp)

end RotaBinary
