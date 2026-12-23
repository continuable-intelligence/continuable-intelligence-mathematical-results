import G1Window.Basic

set_option autoImplicit false

/-!
# Symmetrization and the sign partner: from representatives and forms to the test

* `lmat_partner`: for the partner `σ' = σ ∘ rev` (`partner`, copied module `Cone`),
  `L_{σ'} = -L_σ R` with `R` the reversal of the gap coordinates; so
  `K_{σ'}ᵀ Π K_{σ'} = Rᵀ (K_σᵀ Π K_σ) R` and the splitting (9) passes from `σ` to `σ'`
  (`cone_partner`). Certificates for one permutation of every sign pair give (9) for all `σ`.
* `symM A = (A + Aᵀ)/2`: the quadratic forms of `A` and `symM A` agree, and `lmi7` and the cone
  congruences commute with `symM`.
* `pre_of_forms`: a certificate given by forms (the strict LMI with a margin `ε`, `vᵀ X v ≥ 0`,
  (9) with `P` of nonnegative form for a set of representatives of the sign pairs), with matrices
  that need not be symmetric, gives `PreTest` for the symmetric parts.
-/

namespace G1Window

open Matrix G1AbsStability

/-! ### The sign partner -/

theorem partner_symm {N : ℕ} (τ : Equiv.Perm (Fin (N + 1))) (j : Fin (N + 1)) :
    (partner τ).symm j = Fin.rev (τ.symm j) := by
  rw [Equiv.symm_apply_eq, partner_apply, Fin.rev_rev, Equiv.apply_symm_apply]

theorem lmat_partner {N : ℕ} (τ : Equiv.Perm (Fin (N + 1))) (i k : Fin N) :
    Lmat (partner τ) i k = -Lmat τ i (Fin.rev k) := by
  have h1 := (τ.symm i.castSucc).isLt
  have h2 := (τ.symm (Fin.last N)).isLt
  have h3 := k.isLt
  simp only [Lmat, partner_symm, Fin.val_rev]
  split_ifs <;> (try norm_num) <;> omega

/-- The reversal of the gap coordinates. -/
def revG (N : ℕ) : Fin N ⊕ Fin N → Fin N ⊕ Fin N := Sum.map Fin.rev Fin.rev

theorem kmat_partner {N : ℕ} (τ : Equiv.Perm (Fin (N + 1))) :
    Kmat (partner τ) = -(Kmat τ * (selM (revG N))ᵀ) := by
  rw [mul_selM]
  ext (i | i) (k | k) <;> simp [Kmat, revG, lmat_partner]

/-- **(9) passes to the sign partner.** -/
theorem cone_partner {N : ℕ} (Q : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ)
    (τ : Equiv.Perm (Fin (N + 1)))
    (h : ∃ P Nn : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ,
      (Kmat τ)ᵀ * Q * Kmat τ = P + Nn ∧ P.PosSemidef ∧ ∀ a b, 0 ≤ Nn a b) :
    ∃ P Nn : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ,
      (Kmat (partner τ))ᵀ * Q * Kmat (partner τ) = P + Nn ∧ P.PosSemidef ∧
        ∀ a b, 0 ≤ Nn a b := by
  obtain ⟨P, Nn, hdec, hP, hN⟩ := h
  have e : (Kmat (partner τ))ᵀ * Q * Kmat (partner τ) =
      ((selM (revG N))ᵀ)ᵀ * ((Kmat τ)ᵀ * Q * Kmat τ) * (selM (revG N))ᵀ := by
    rw [kmat_partner]
    simp only [transpose_neg, transpose_mul, neg_mul, mul_neg, neg_neg, Matrix.mul_assoc]
  rw [e]
  exact split_congr _ (fun a b => selM_nonneg _ b a) hdec hP hN

/-! ### Symmetric parts -/

/-- The symmetric part `(A + Aᵀ)/2`. -/
noncomputable def symM {ι : Type*} (A : Matrix ι ι ℝ) : Matrix ι ι ℝ := (1 / 2 : ℝ) • (A + Aᵀ)

theorem symM_transpose {ι : Type*} (A : Matrix ι ι ℝ) : (symM A)ᵀ = symM A := by
  simp only [symM, transpose_smul, transpose_add, transpose_transpose, add_comm]

theorem vform_symM {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) (v : ι → ℝ) :
    vform (symM A) v = vform A v := by
  rw [symM, vform_smul, vform_add, vform_transpose]
  ring

theorem symM_add {ι : Type*} (A B : Matrix ι ι ℝ) : symM (A + B) = symM A + symM B := by
  simp only [symM, transpose_add, ← smul_add]
  congr 1
  abel

theorem congr_symM {ι κ' : Type*} [Fintype ι] (K : Matrix ι κ' ℝ) (Q : Matrix ι ι ℝ) :
    Kᵀ * symM Q * K = symM (Kᵀ * Q * K) := by
  simp only [symM, transpose_mul, transpose_transpose, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]

theorem lmi7_symM (M : ℕ) (κ : ℝ)
    (Q : Matrix (Fin (M + 1) ⊕ Fin (M + 1)) (Fin (M + 1) ⊕ Fin (M + 1)) ℝ)
    (X : Matrix (SIdx M) (SIdx M) ℝ) :
    lmi7 M κ (symM Q) (symM X) = symM (lmi7 M κ Q X) := by
  simp only [lmi7, symM, transpose_add, transpose_sub, transpose_mul, transpose_transpose,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc,
    smul_add, smul_sub]
  abel

/-- **From a certificate by forms to `PreTest`.** -/
theorem pre_of_forms {M : ℕ} {κ : ℝ}
    (Q : Matrix (Fin (M + 1) ⊕ Fin (M + 1)) (Fin (M + 1) ⊕ Fin (M + 1)) ℝ)
    (X : Matrix (SIdx M) (SIdx M) ℝ) {ε : ℝ} (hε : 0 < ε)
    (hS : ∀ v, 0 ≤ vform (-lmi7 M κ Q X - ε • (1 : Matrix (VIdx M) (VIdx M) ℝ)) v)
    (hX : ∀ v, 0 ≤ vform X v)
    (S : Set (Equiv.Perm (Fin (M + 1 + 1)))) (hSpair : ∀ σ, σ ∈ S ∨ partner σ ∈ S)
    (hcert : ∀ σ ∈ S, ∃ P Nn : Matrix (Fin (M + 1) ⊕ Fin (M + 1)) (Fin (M + 1) ⊕ Fin (M + 1)) ℝ,
      (Kmat σ)ᵀ * Q * Kmat σ = P + Nn ∧ (∀ w, 0 ≤ w ⬝ᵥ P *ᵥ w) ∧ ∀ a b, 0 ≤ Nn a b) :
    PreTest M κ (symM Q) (symM X) := by
  have hsym : ∀ σ ∈ S, ∃ P Nn : Matrix (Fin (M + 1) ⊕ Fin (M + 1)) (Fin (M + 1) ⊕ Fin (M + 1)) ℝ,
      (Kmat σ)ᵀ * symM Q * Kmat σ = P + Nn ∧ P.PosSemidef ∧ ∀ a b, 0 ≤ Nn a b := by
    intro σ hσ
    obtain ⟨P, Nn, hdec, hP, hN⟩ := hcert σ hσ
    refine ⟨symM P, symM Nn, ?_, posSemidef_of_form _ (symM_transpose P) fun w => ?_,
      fun a b => ?_⟩
    · rw [congr_symM, hdec, symM_add]
    · rw [vform_symM]; exact hP w
    · simp only [symM, Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply, smul_eq_mul]
      have := hN a b
      have := hN b a
      positivity
  refine ⟨symM_transpose Q, ?_, posSemidef_of_form _ (symM_transpose X) fun v => ?_,
    fun σ => ?_⟩
  · rw [lmi7_symM]
    refine posDef_of_margin _ (by rw [transpose_neg, symM_transpose]) hε fun v => ?_
    have h := hS v
    simp only [sub_eq_add_neg, vform_add, vform_neg, vform_smul, vform_one] at h
    rw [vform_neg, vform_symM]
    linarith
  · rw [vform_symM]; exact hX v
  · rcases hSpair σ with h | h
    · exact hsym σ h
    · have := cone_partner (symM Q) (partner σ) (hsym _ h)
      rwa [partner_partner] at this

end G1Window
