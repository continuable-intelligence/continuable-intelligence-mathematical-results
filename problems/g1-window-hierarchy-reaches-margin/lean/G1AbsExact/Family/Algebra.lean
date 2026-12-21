import G1AbsExact.CertK0.Lower

set_option autoImplicit false

/-!
# The matrix of (7) along the family: a cubic in the parameter `s`

The parameter law: `1/κ = 34/73 + η₀ s` with `η₀ = 50/107 - 34/73 = 12/7811`; `s = 0` is
`κ* = 73/34` (the slope of the period-three free oscillation), `s = 1` is `κ = 107/50`. Only the
entry `-1/κ` of the row of `x_t` depends on `κ`, so
`Φ(κ) = Φ* + s E_Φ`, `Ω(κ) = Ω* + s E_Ω` (`phiM_split`, `omegaM_split`) with `Φ* = Φ(73/34)`,
`Ω* = Ω(73/34)` and one entry `-η₀` in `E_Φ`, `E_Ω`. With `Π(s) = Π₀ + s Π₁`, `X(s) = X₀ + s X₁`
the matrix of (7) is `L₀ + s L₁ + s² L₂ + s³ L₃` (`lmi7_family`), the four coefficients written over
`ℚ` (`coefL`) and cast.
-/

namespace G1AbsExact.Family

open Matrix G1AbsStability G1AbsExact.CertK0

/-- `η₀ = 50/107 - 34/73`. -/
def eta0 : ℚ := 12 / 7811

/-- The cast of a rational matrix. -/
noncomputable abbrev rc {α β : Type*} (A : Matrix α β ℚ) : Matrix α β ℝ := A.map (Rat.cast : ℚ → ℝ)

theorem rc_add {α β : Type*} (A B : Matrix α β ℚ) : rc (A + B) = rc A + rc B := by
  ext; simp

theorem rc_sub {α β : Type*} (A B : Matrix α β ℚ) : rc (A - B) = rc A - rc B := by
  ext; simp

theorem rc_neg {α β : Type*} (A : Matrix α β ℚ) : rc (-A) = -rc A := by
  ext; simp

theorem rc_mul {α β γ : Type*} [Fintype β] (A : Matrix α β ℚ) (B : Matrix β γ ℚ) :
    rc (A * B) = rc A * rc B := by
  ext; simp [Matrix.mul_apply]

theorem rc_transpose {α β : Type*} (A : Matrix α β ℚ) : rc Aᵀ = (rc A)ᵀ := by
  ext; simp

/-- `E_Φ`: the entry `-η₀` in the row of `ξx₊[0] = x_t` and the column of `w`. -/
def ePhiQ : Matrix (SIdx 4) (VIdx 4) ℚ :=
  Matrix.of fun r c => if r = Sum.inr (Sum.inl 0) ∧ c = Sum.inr () then -eta0 else 0

/-- `E_Ω`: the entry `-η₀` in the row of `x_t` and the column of `w`. -/
def eOmQ : Matrix (Fin 5 ⊕ Fin 5) (VIdx 4) ℚ :=
  Matrix.of fun r c => if r = Sum.inl 0 ∧ c = Sum.inr () then -eta0 else 0

/-- `Φ* = Φ(73/34)`, `Ω* = Ω(73/34)` over `ℚ`. -/
def phiS : Matrix (SIdx 4) (VIdx 4) ℚ := phiM 4 (73 / 34 : ℚ)
def omegaS : Matrix (Fin 5 ⊕ Fin 5) (VIdx 4) ℚ := omegaM 4 (73 / 34 : ℚ)
def i0S : Matrix (SIdx 4) (VIdx 4) ℚ := i0M 4

theorem rowX_split {κ s : ℝ} (hκ : κ⁻¹ = 34 / 73 + (12 / 7811) * s) (c : VIdx 4) :
    rowX 4 κ c = rowX 4 (((73 / 34 : ℚ) : ℝ)) c +
      s * (if c = Sum.inr () then -((12 / 7811 : ℚ) : ℝ) else 0) := by
  simp only [rowX, Pi.add_apply, Pi.single_apply]
  split_ifs <;> simp_all
  ring

theorem omegaM_split {κ s : ℝ} (hκ : κ⁻¹ = 34 / 73 + (12 / 7811) * s) :
    omegaM 4 κ = rc omegaS + s • rc eOmQ := by
  ext r c
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, rc, Matrix.map_apply, omegaS,
    omegaM_cast]
  simp only [omegaM, Matrix.of_apply, eOmQ, eta0]
  rcases r with i | i <;> refine Fin.cases ?_ (fun j => ?_) i
  · simp only [omegaRow, Fin.cases_zero]
    rw [rowX_split hκ c]
    split_ifs <;> simp_all
  · simp only [omegaRow, Fin.cases_succ]
    have : (Sum.inl j.succ : Fin 5 ⊕ Fin 5) ≠ Sum.inl 0 := fun h => by
      simp only [Sum.inl.injEq] at h; exact Fin.succ_ne_zero j h
    simp [this]
  · simp [omegaRow, rowY]
  · simp [omegaRow]

theorem phiM_split {κ s : ℝ} (hκ : κ⁻¹ = 34 / 73 + (12 / 7811) * s) :
    phiM 4 κ = rc phiS + s • rc ePhiQ := by
  ext r c
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, rc, Matrix.map_apply, phiS,
    phiM_cast]
  have ho := congrFun (congrFun (omegaM_split hκ) (Sum.inl 0)) c
  have hoS := omegaM_cast 4 (73 / 34 : ℚ) (Sum.inl 0) c
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, rc, Matrix.map_apply, omegaS,
    hoS] at ho
  simp only [eOmQ, Matrix.of_apply, true_and] at ho
  rcases r with a | i | i
  · simp [phiM, phiRow, ePhiQ]
  · refine Fin.cases ?_ (fun j => ?_) i
    · simp only [phiM, Matrix.of_apply, phiRow, Fin.castSucc_zero, ePhiQ, true_and]
      simp only [omegaM, Matrix.of_apply] at ho
      rw [ho]
    · simp only [phiM, Matrix.of_apply, phiRow, omegaRow, ePhiQ]
      have h1 : (Fin.succ j).castSucc = (Fin.castSucc j).succ := rfl
      have h2 : (Sum.inr (Sum.inl j.succ) : SIdx 4) ≠ Sum.inr (Sum.inl 0) := fun h => by
        simp only [Sum.inr.injEq, Sum.inl.injEq] at h; exact Fin.succ_ne_zero j h
      simp [h1, h2]
  · simp only [phiM, Matrix.of_apply, phiRow, ePhiQ]
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [omegaRow, rowY]
    · simp [omegaRow]

/-- `(P + s E)ᵀ (X₀ + s X₁) (P + s E)` as a cubic in `s`. -/
theorem expand3 {α β : Type*} [Fintype α] (P E : Matrix α β ℝ)
    (X0 X1 : Matrix α α ℝ) (s : ℝ) :
    (P + s • E)ᵀ * (X0 + s • X1) * (P + s • E) =
      Pᵀ * X0 * P + s • (Eᵀ * X0 * P + Pᵀ * X0 * E + Pᵀ * X1 * P) +
        s ^ 2 • (Eᵀ * X0 * E + Eᵀ * X1 * P + Pᵀ * X1 * E) + s ^ 3 • (Eᵀ * X1 * E) := by
  simp only [transpose_add, transpose_smul, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul,
    Matrix.mul_smul, smul_add, smul_smul]
  module

/-- The four coefficients of the cubic, over `ℚ`: `L = Φᵀ X Φ - I₀ᵀ X I₀ + Ωᵀ Π Ω`. -/
def coefL (Q0 Q1 : Matrix (Fin 5 ⊕ Fin 5) (Fin 5 ⊕ Fin 5) ℚ) (X0 X1 : Matrix (SIdx 4) (SIdx 4) ℚ) :
    Fin 4 → Matrix (VIdx 4) (VIdx 4) ℚ
  | 0 => phiSᵀ * X0 * phiS - i0Sᵀ * X0 * i0S + omegaSᵀ * Q0 * omegaS
  | 1 => ePhiQᵀ * X0 * phiS + phiSᵀ * X0 * ePhiQ + phiSᵀ * X1 * phiS - i0Sᵀ * X1 * i0S +
      (eOmQᵀ * Q0 * omegaS + omegaSᵀ * Q0 * eOmQ + omegaSᵀ * Q1 * omegaS)
  | 2 => ePhiQᵀ * X0 * ePhiQ + ePhiQᵀ * X1 * phiS + phiSᵀ * X1 * ePhiQ +
      (eOmQᵀ * Q0 * eOmQ + eOmQᵀ * Q1 * omegaS + omegaSᵀ * Q1 * eOmQ)
  | 3 => ePhiQᵀ * X1 * ePhiQ + eOmQᵀ * Q1 * eOmQ

theorem i0M_rc : (i0M 4 : Matrix (SIdx 4) (VIdx 4) ℝ) = rc i0S := by
  ext r c
  simp only [rc, Matrix.map_apply, i0S, i0M_cast]

/-- **The cubic.** Along the law `1/κ = 34/73 + η₀ s`, the matrix of (7) with `Π(s) = Π₀ + s Π₁`,
`X(s) = X₀ + s X₁` is `Σ_d s^d L_d`. -/
theorem lmi7_family {κ s : ℝ} (hκ : κ⁻¹ = 34 / 73 + (12 / 7811) * s)
    (Q0 Q1 : Matrix (Fin 5 ⊕ Fin 5) (Fin 5 ⊕ Fin 5) ℚ) (X0 X1 : Matrix (SIdx 4) (SIdx 4) ℚ) :
    lmi7 4 κ (rc Q0 + s • rc Q1) (rc X0 + s • rc X1) =
      rc (coefL Q0 Q1 X0 X1 0) + s • rc (coefL Q0 Q1 X0 X1 1) +
        s ^ 2 • rc (coefL Q0 Q1 X0 X1 2) + s ^ 3 • rc (coefL Q0 Q1 X0 X1 3) := by
  rw [lmi7, phiM_split hκ, omegaM_split hκ, i0M_rc, expand3, expand3]
  simp only [coefL, rc_add, rc_sub, rc_mul, rc_transpose, Matrix.add_mul, Matrix.mul_add,
    Matrix.smul_mul, Matrix.mul_smul, smul_add, smul_sub]
  module

end G1AbsExact.Family
