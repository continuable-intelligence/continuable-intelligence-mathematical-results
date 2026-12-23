import G1AbsStability.StrictLMI

set_option autoImplicit false

/-!
# The matrix of the LMI (7): `dForm κ Q X s ξx ξy w 0 = vᵀ L v`

For every window length `N = M + 1`, with `v = (η, w)` indexed by `VIdx M = SIdx M ⊕ Unit`
(the product state first, then the input `w = y_t`). The step at `d = 0` is linear in `v`:
`η' = Φ v`, `η = I₀ v`, `z = Ω v` (`phiM`, `i0M`, `omegaM`, written over any field so that the
same matrices serve the rational certificate and the real theorem). Hence
`dForm κ Q X s ξx ξy w 0 = vᵀ (Φᵀ X Φ - I₀ᵀ X I₀ + Ωᵀ Q Ω) v` (`dForm_zero_eq_vform`), the first
matrix of (7) of arXiv:2607.23599v1 for the product realization of `Ψ_N` and `G₁ - 1/κ`.

`hS_of_vform`: `vᵀ (-L - ε I) v ≥ 0` for all `v` is exactly the hypothesis `hS` of
`robustlyStable_of_cert`.
-/

namespace G1AbsStability

open Matrix

/-- Index of `v = (η, w)`. -/
abbrev VIdx (M : ℕ) : Type := SIdx M ⊕ Unit

section Field

variable {K : Type*} [Field K]

/-- The row of `x_t = C s - w/κ`. -/
def rowX (M : ℕ) (κ : K) : VIdx M → K :=
  Pi.single (Sum.inl (Sum.inl 0)) (11 / 10) + Pi.single (Sum.inl (Sum.inl 1)) (3 / 5) +
    Pi.single (Sum.inr ()) (-κ⁻¹)

/-- The row of `y_t = w`. -/
def rowY (M : ℕ) : VIdx M → K := Pi.single (Sum.inr ()) 1

/-- The rows of `Ω`: the window `z = (x_t, ξx, w, ξy)`. -/
def omegaRow (M : ℕ) (κ : K) : Fin (M + 1) ⊕ Fin (M + 1) → VIdx M → K
  | Sum.inl i => Fin.cases (rowX M κ) (fun j => Pi.single (Sum.inl (Sum.inr (Sum.inl j))) 1) i
  | Sum.inr i => Fin.cases (rowY M) (fun j => Pi.single (Sum.inl (Sum.inr (Sum.inr j))) 1) i

/-- The row of the next plant state. -/
def rowS (M : ℕ) : Fin 2 → VIdx M → K :=
  ![Pi.single (Sum.inl (Sum.inl 0)) (-9 / 5) + Pi.single (Sum.inl (Sum.inl 1)) (-9 / 10) +
      Pi.single (Sum.inr ()) 1,
    Pi.single (Sum.inl (Sum.inl 0)) 1]

/-- The rows of `Φ`: the next product state, plant `A s + B w`, then the windows without their
last entry. -/
def phiRow (M : ℕ) (κ : K) : SIdx M → VIdx M → K
  | Sum.inl a => rowS M a
  | Sum.inr (Sum.inl i) => omegaRow M κ (Sum.inl i.castSucc)
  | Sum.inr (Sum.inr i) => omegaRow M κ (Sum.inr i.castSucc)

/-- `Ω`. -/
def omegaM (M : ℕ) (κ : K) : Matrix (Fin (M + 1) ⊕ Fin (M + 1)) (VIdx M) K :=
  Matrix.of (omegaRow M κ)

/-- `Φ`. -/
def phiM (M : ℕ) (κ : K) : Matrix (SIdx M) (VIdx M) K := Matrix.of (phiRow M κ)

/-- The current product state `η = I₀ v`. -/
def i0M (M : ℕ) : Matrix (SIdx M) (VIdx M) K := Matrix.of fun r => Pi.single (Sum.inl r) 1

/-- The first matrix of (7): `Φᵀ X Φ - I₀ᵀ X I₀ + Ωᵀ Q Ω`. -/
def lmi7 (M : ℕ) (κ : K) (Q : Matrix (Fin (M + 1) ⊕ Fin (M + 1)) (Fin (M + 1) ⊕ Fin (M + 1)) K)
    (X : Matrix (SIdx M) (SIdx M) K) : Matrix (VIdx M) (VIdx M) K :=
  (phiM (K := K) M κ).transpose * X * phiM (K := K) M κ -
      (i0M (K := K) M).transpose * X * i0M (K := K) M +
    (omegaM (K := K) M κ).transpose * Q * omegaM (K := K) M κ

end Field

/-- `v = (η, w)`. -/
def vecOf {M : ℕ} (s : Fin 2 → ℝ) (ξx ξy : Fin M → ℝ) (w : ℝ) : VIdx M → ℝ :=
  Sum.elim (stateVec s ξx ξy) (fun _ => w)

theorem of_mulVec {α β : Type*} [Fintype β] (f : α → β → ℝ) (v : β → ℝ) (r : α) :
    (Matrix.of f *ᵥ v) r = f r ⬝ᵥ v := rfl

theorem rowX_dot {M : ℕ} (κ : ℝ) (s : Fin 2 → ℝ) (ξx ξy : Fin M → ℝ) (w : ℝ) :
    rowX M κ ⬝ᵥ vecOf s ξx ξy w = plantOut s - w / κ := by
  simp only [rowX, add_dotProduct, single_dotProduct]
  simp [vecOf, stateVec, plantOut]
  ring

theorem omegaM_mulVec {M : ℕ} (κ : ℝ) (s : Fin 2 → ℝ) (ξx ξy : Fin M → ℝ) (w : ℝ) :
    omegaM M κ *ᵥ vecOf s ξx ξy w = winVec κ s ξx ξy w := by
  funext r
  rw [omegaM, of_mulVec]
  rcases r with i | i
  · refine Fin.cases ?_ (fun j => ?_) i
    · simp only [omegaRow, Fin.cases_zero, rowX_dot, winVec, Sum.elim_inl, Fin.cons_zero]
    · simp only [omegaRow, Fin.cases_succ, single_dotProduct, winVec, Sum.elim_inl,
        Fin.cons_succ, one_mul]
      simp [vecOf, stateVec]
  · refine Fin.cases ?_ (fun j => ?_) i
    · simp only [omegaRow, Fin.cases_zero, rowY, single_dotProduct, winVec, Sum.elim_inr,
        Fin.cons_zero, one_mul]
      simp [vecOf]
    · simp only [omegaRow, Fin.cases_succ, single_dotProduct, winVec, Sum.elim_inr,
        Fin.cons_succ, one_mul]
      simp [vecOf, stateVec]

theorem phiM_mulVec {M : ℕ} (κ : ℝ) (s : Fin 2 → ℝ) (ξx ξy : Fin M → ℝ) (w : ℝ) :
    phiM M κ *ᵥ vecOf s ξx ξy w = nextState κ s ξx ξy w := by
  have hw := omegaM_mulVec κ s ξx ξy w
  funext r
  rw [phiM, of_mulVec]
  rcases r with a | i | i
  · fin_cases a
    · simp only [phiRow, rowS, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, add_dotProduct,
        single_dotProduct]
      simp [vecOf, stateVec, nextState, plantNext]
      ring
    · simp only [phiRow, rowS, Fin.mk_one, Fin.isValue, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, single_dotProduct]
      simp [vecOf, stateVec, nextState, plantNext]
  · have := congrFun hw (Sum.inl i.castSucc)
    rw [omegaM, of_mulVec] at this
    simp only [phiRow, this, nextState, stateVec, winVec, Sum.elim_inl, Sum.elim_inr]
  · have := congrFun hw (Sum.inr i.castSucc)
    rw [omegaM, of_mulVec] at this
    simp only [phiRow, this, nextState, stateVec, winVec, Sum.elim_inr]

theorem i0M_mulVec {M : ℕ} (s : Fin 2 → ℝ) (ξx ξy : Fin M → ℝ) (w : ℝ) :
    i0M M *ᵥ vecOf s ξx ξy w = stateVec s ξx ξy := by
  funext r
  rw [i0M, of_mulVec, single_dotProduct]
  simp [vecOf]

theorem vform_mulVec {α β : Type*} [Fintype α] [Fintype β] (A : Matrix α β ℝ)
    (X : Matrix α α ℝ) (v : β → ℝ) : vform X (A *ᵥ v) = vform (Aᵀ * X * A) v := by
  simp only [vform, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]

/-- **The bridge.** At `d = 0` the step form is the quadratic form of the matrix of (7). -/
theorem dForm_zero_eq_vform {M : ℕ} (κ : ℝ)
    (Q : Matrix (Fin (M + 1) ⊕ Fin (M + 1)) (Fin (M + 1) ⊕ Fin (M + 1)) ℝ)
    (X : Matrix (SIdx M) (SIdx M) ℝ) (s : Fin 2 → ℝ) (ξx ξy : Fin M → ℝ) (w : ℝ) :
    dForm κ Q X s ξx ξy w 0 = vform (lmi7 M κ Q X) (vecOf s ξx ξy w) := by
  rw [dForm_zero, ← phiM_mulVec, ← i0M_mulVec s ξx ξy w, ← omegaM_mulVec, vform_mulVec,
    vform_mulVec, vform_mulVec, lmi7]
  simp only [vform, add_mulVec, sub_mulVec, dotProduct_add, dotProduct_sub]

theorem dot_vecOf {M : ℕ} (s : Fin 2 → ℝ) (ξx ξy : Fin M → ℝ) (w : ℝ) :
    vecOf s ξx ξy w ⬝ᵥ vecOf s ξx ξy w = stateVec s ξx ξy ⬝ᵥ stateVec s ξx ξy + w ^ 2 := by
  simp [vecOf, dotProduct, Fintype.sum_sum_type, sq]

/-- `vᵀ (-L - ε I) v ≥ 0` for every `v` gives the hypothesis `hS` of `robustlyStable_of_cert`. -/
theorem hS_of_vform {M : ℕ} (κ : ℝ)
    (Q : Matrix (Fin (M + 1) ⊕ Fin (M + 1)) (Fin (M + 1) ⊕ Fin (M + 1)) ℝ)
    (X : Matrix (SIdx M) (SIdx M) ℝ) (ε : ℝ)
    (h : ∀ v, 0 ≤ vform (-lmi7 M κ Q X - ε • (1 : Matrix (VIdx M) (VIdx M) ℝ)) v) :
    ∀ s ξx ξy w,
      dForm κ Q X s ξx ξy w 0 ≤ -ε * (stateVec s ξx ξy ⬝ᵥ stateVec s ξx ξy + w ^ 2) := by
  intro s ξx ξy w
  have hv := h (vecOf s ξx ξy w)
  rw [dForm_zero_eq_vform, ← dot_vecOf]
  simp only [vform, sub_mulVec, neg_mulVec, smul_mulVec, one_mulVec, dotProduct_sub,
    dotProduct_neg, dotProduct_smul, smul_eq_mul] at hv ⊢
  linarith

end G1AbsStability
