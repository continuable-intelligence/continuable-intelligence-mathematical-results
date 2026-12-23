import MubTenMaximum.Central

set_option autoImplicit false

/-!
# The witness of relations (a), (b) in the form `signInv (B x) (e x)`

`kRel_witness` is stated for four involutions; here the same four involutions `X ⊗ 1`, `Z ⊗ 1`,
`XZ ⊗ XZ`, `1 ⊗ X` on `ℂ^4` are written as `B diag(ε) Bᴴ` with unitary eigenbases `B` (entries `0`,
`±1/√2`, or the identity) and balanced sign vectors `ε`, so `not_kRel_signInv` is not vacuous in the
form in which `KPrime` uses it. `sandwich_apply` reads the entries of `M diag(e) Mᴴ` as one sum;
`kRel_pauli` states relations (a), (b) on the four explicit matrices. A check, not used in any
proof. Decide sites: none.
-/

namespace MubTenMaximum

open Matrix

/-- `(√2)⁻¹` as a complex number. -/
noncomputable def invSqrtTwo : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹

theorem invSqrtTwo_mul_star : invSqrtTwo * star invSqrtTwo = (2 : ℂ)⁻¹ := by
  rw [invSqrtTwo, star_inv₀, Complex.star_def, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul,
    Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

theorem signInv_invSqrtTwo {M : Matrix (Fin 4) (Fin 4) ℂ} (e : Fin 4 → ℂ) :
    signInv (invSqrtTwo • M) e = (2 : ℂ)⁻¹ • (M * diagonal e * Mᴴ) := by
  rw [signInv, conjTranspose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    invSqrtTwo_mul_star]

theorem invSqrtTwo_smul_mem {M : Matrix (Fin 4) (Fin 4) ℂ} (hM : M * Mᴴ = (2 : ℂ) • 1) :
    invSqrtTwo • M ∈ unitaryGroup (Fin 4) ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_smul, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul, invSqrtTwo_mul_star, hM, smul_smul]
  norm_num

theorem sandwich_apply {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (e : Fin n → ℂ) (a b : Fin n) :
    (M * diagonal e * Mᴴ) a b = ∑ k, M a k * e k * star (M b k) := by
  rw [Matrix.mul_apply]
  simp only [mul_diagonal, conjTranspose_apply]

/-- Relations (a) and (b) on the four explicit Pauli matrices of `kRel_witness`. -/
theorem kRel_pauli : KRel ![pauliX1, pauliZ1, pauliWW, pauliIX] := by
  refine ⟨fun x y hxy => ?_, ?_⟩
  · fin_cases x <;> fin_cases y <;> (try exact absurd rfl hxy) <;> ext a b <;> fin_cases a <;>
      fin_cases b <;> simp [pauliX1, pauliZ1, pauliWW, mul_apply, Fin.sum_univ_four]
  · ext a b
    fin_cases a <;> fin_cases b <;>
      simp [pauliX1, pauliZ1, pauliWW, pauliIX, mul_apply, Fin.sum_univ_four]

/-- `√2 (H ⊗ 1)`, columns eigenvectors of `X ⊗ 1` for the signs `(1, 1, -1, -1)`. -/
def eigX1 : Matrix (Fin 4) (Fin 4) ℂ := !![1, 0, 1, 0; 0, 1, 0, 1; 1, 0, -1, 0; 0, 1, 0, -1]

/-- `√2` times eigenvectors of `XZ ⊗ XZ` for the signs `(1, 1, -1, -1)`. -/
def eigWW : Matrix (Fin 4) (Fin 4) ℂ := !![1, 0, 1, 0; 0, 1, 0, 1; 0, -1, 0, 1; 1, 0, -1, 0]

/-- `√2 (1 ⊗ H)`, columns eigenvectors of `1 ⊗ X` for the signs `(1, -1, 1, -1)`. -/
def eigIX : Matrix (Fin 4) (Fin 4) ℂ := !![1, 1, 0, 0; 1, -1, 0, 0; 0, 0, 1, 1; 0, 0, 1, -1]

/-- A check, not used in any proof: relations (a)
and (b) hold for `signInv (B x) (e x)` with four unitary bases and balanced sign vectors at
`d = 4`. -/
theorem kRel_signInv_witness :
    ∃ (B : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ) (e : Fin 4 → Fin 4 → ℂ),
      (∀ x, B x ∈ unitaryGroup (Fin 4) ℂ) ∧ (∀ x, BalancedSigns (e x)) ∧
        KRel (fun x => signInv (B x) (e x)) := by
  have hs : ∀ M : Matrix (Fin 4) (Fin 4) ℂ, M = eigX1 ∨ M = eigWW ∨ M = eigIX →
      M * Mᴴ = (2 : ℂ) • 1 := by
    rintro M (rfl | rfl | rfl) <;> ext a b <;> rw [mul_apply, Fin.sum_univ_four] <;>
      fin_cases a <;> fin_cases b <;> simp [eigX1, eigWW, eigIX] <;> norm_num
  have h0 : signInv (invSqrtTwo • eigX1) ![1, 1, -1, -1] = pauliX1 := by
    rw [signInv_invSqrtTwo]
    ext a b
    rw [Matrix.smul_apply, sandwich_apply, Fin.sum_univ_four]
    fin_cases a <;> fin_cases b <;> simp [eigX1, pauliX1] <;> norm_num
  have h1 : signInv 1 ![1, 1, -1, -1] = pauliZ1 := by
    rw [signInv, Matrix.one_mul, conjTranspose_one, Matrix.mul_one]
    ext a b; fin_cases a <;> fin_cases b <;> simp [pauliZ1, diagonal]
  have h2 : signInv (invSqrtTwo • eigWW) ![1, 1, -1, -1] = pauliWW := by
    rw [signInv_invSqrtTwo]
    ext a b
    rw [Matrix.smul_apply, sandwich_apply, Fin.sum_univ_four]
    fin_cases a <;> fin_cases b <;> simp [eigWW, pauliWW] <;> norm_num
  have h3 : signInv (invSqrtTwo • eigIX) ![1, -1, 1, -1] = pauliIX := by
    rw [signInv_invSqrtTwo]
    ext a b
    rw [Matrix.smul_apply, sandwich_apply, Fin.sum_univ_four]
    fin_cases a <;> fin_cases b <;> simp [eigIX, pauliIX] <;> norm_num
  refine ⟨![invSqrtTwo • eigX1, 1, invSqrtTwo • eigWW, invSqrtTwo • eigIX],
    ![![1, 1, -1, -1], ![1, 1, -1, -1], ![1, 1, -1, -1], ![1, -1, 1, -1]], ?_, ?_, ?_⟩
  · intro x
    fin_cases x
    · exact invSqrtTwo_smul_mem (hs _ (Or.inl rfl))
    · exact Submonoid.one_mem _
    · exact invSqrtTwo_smul_mem (hs _ (Or.inr (Or.inl rfl)))
    · exact invSqrtTwo_smul_mem (hs _ (Or.inr (Or.inr rfl)))
  · intro x
    fin_cases x <;> refine ⟨fun a => ?_, ?_⟩ <;> (try fin_cases a) <;>
      simp [Fin.sum_univ_four]
  · convert kRel_pauli using 1
    funext x
    fin_cases x
    exacts [h0, h1, h2, h3]

end MubTenMaximum
