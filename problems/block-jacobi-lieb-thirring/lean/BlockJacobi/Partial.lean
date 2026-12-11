import BlockJacobi.Poisson

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

/-!
# Sums of eigenvalues above a level

`above T c = ∑ (λ_i - c)₊`. It is the maximum of `tr Γ (T - c)` over `0 ≤ Γ ≤ 1`, so it does not
grow under an entrywise multiplier which is positive semidefinite with unit diagonal.
-/

namespace BlockJacobi

open Finset Matrix
open scoped ComplexOrder

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- `tr (T - c)₊`. -/
noncomputable def above {T : Matrix κ κ ℂ} (hT : T.IsHermitian) (c : ℝ) : ℝ :=
  ∑ i, max (hT.eigenvalues i - c) 0

theorem spectral {T : Matrix κ κ ℂ} (hT : T.IsHermitian) :
    T = (hT.eigenvectorUnitary : Matrix κ κ ℂ) *
      diagonal (fun i => (hT.eigenvalues i : ℂ)) *
        (hT.eigenvectorUnitary : Matrix κ κ ℂ)ᴴ := by
  conv_lhs => rw [hT.spectral_theorem, Unitary.conjStarAlgAut_apply]
  rfl

theorem unitary_mul {T : Matrix κ κ ℂ} (hT : T.IsHermitian) :
    (hT.eigenvectorUnitary : Matrix κ κ ℂ)ᴴ * (hT.eigenvectorUnitary : Matrix κ κ ℂ) = 1 :=
  Unitary.coe_star_mul_self hT.eigenvectorUnitary

theorem unitary_mul' {T : Matrix κ κ ℂ} (hT : T.IsHermitian) :
    (hT.eigenvectorUnitary : Matrix κ κ ℂ) * (hT.eigenvectorUnitary : Matrix κ κ ℂ)ᴴ = 1 :=
  Unitary.coe_mul_star_self hT.eigenvectorUnitary

theorem trace_mul_spectral {T : Matrix κ κ ℂ} (hT : T.IsHermitian) (Γ : Matrix κ κ ℂ) (c : ℝ) :
    ((Γ * T).trace).re - c * (Γ.trace).re =
      ∑ i, (hT.eigenvalues i - c) *
        (((hT.eigenvectorUnitary : Matrix κ κ ℂ)ᴴ * Γ * hT.eigenvectorUnitary) i i).re := by
  set U : Matrix κ κ ℂ := (hT.eigenvectorUnitary : Matrix κ κ ℂ) with hU
  set P := Uᴴ * Γ * U with hP
  have h1 : (Γ * T).trace = (P * diagonal (fun i => (hT.eigenvalues i : ℂ))).trace := by
    conv_lhs => rw [spectral hT]
    rw [← hU, ← Matrix.mul_assoc, trace_mul_comm, hP]
    simp only [Matrix.mul_assoc]
  have h2 : Γ.trace = P.trace := by
    rw [hP, Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc, hU, unitary_mul', Matrix.mul_one]
  rw [h1, h2]
  simp only [Matrix.trace, diag_apply, mul_diagonal, Complex.re_sum, Complex.re_mul_ofReal, mul_sum,
    ← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by ring

theorem trace_le_above {T : Matrix κ κ ℂ} (hT : T.IsHermitian) {Γ : Matrix κ κ ℂ}
    (h0 : Γ.PosSemidef) (h1 : (1 - Γ).PosSemidef) (c : ℝ) :
    ((Γ * T).trace).re - c * (Γ.trace).re ≤ above hT c := by
  rw [trace_mul_spectral hT, above]
  refine sum_le_sum fun i _ => ?_
  have e0 := (Complex.nonneg_iff.mp
    ((h0.conjTranspose_mul_mul_same (hT.eigenvectorUnitary : Matrix κ κ ℂ)).diag_nonneg
      (i := i))).1
  have e1 := (Complex.nonneg_iff.mp
    ((h1.conjTranspose_mul_mul_same (hT.eigenvectorUnitary : Matrix κ κ ℂ)).diag_nonneg
      (i := i))).1
  rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, unitary_mul, Matrix.sub_apply, one_apply_eq,
    Complex.sub_re, Complex.one_re] at e1
  set p := (((hT.eigenvectorUnitary : Matrix κ κ ℂ)ᴴ * Γ * hT.eigenvectorUnitary) i i).re
  rcases le_total (hT.eigenvalues i - c) 0 with h | h
  · rw [max_eq_right h]
    exact mul_nonpos_of_nonpos_of_nonneg h e0
  · rw [max_eq_left h]
    nlinarith

theorem exists_trace_eq_above {T : Matrix κ κ ℂ} (hT : T.IsHermitian) (c : ℝ) :
    ∃ Γ : Matrix κ κ ℂ, Γ.PosSemidef ∧ (1 - Γ).PosSemidef ∧
      ((Γ * T).trace).re - c * (Γ.trace).re = above hT c := by
  set U : Matrix κ κ ℂ := (hT.eigenvectorUnitary : Matrix κ κ ℂ) with hU
  let d : κ → ℂ := fun i => if c < hT.eigenvalues i then 1 else 0
  refine ⟨U * diagonal d * Uᴴ, ?_, ?_, ?_⟩
  · refine (PosSemidef.diagonal fun i => ?_).mul_mul_conjTranspose_same U
    simp only [d, Pi.zero_apply]
    split_ifs <;> simp
  · have h : 1 - U * diagonal d * Uᴴ = U * diagonal (fun i => 1 - d i) * Uᴴ := by
      have h' : diagonal (fun i => 1 - d i) = 1 - diagonal d := by
        rw [← diagonal_one, diagonal_sub]
      rw [h', Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, hU, unitary_mul']
    rw [h]
    refine (PosSemidef.diagonal fun i => ?_).mul_mul_conjTranspose_same U
    simp only [d, Pi.zero_apply]
    split_ifs <;> simp
  · rw [trace_mul_spectral hT, above]
    refine sum_congr rfl fun i _ => ?_
    have h : (hT.eigenvectorUnitary : Matrix κ κ ℂ)ᴴ * (U * diagonal d * Uᴴ) *
        hT.eigenvectorUnitary = diagonal d := by
      rw [← hU, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ, ← Matrix.mul_assoc Uᴴ,
        hU, unitary_mul, Matrix.one_mul, Matrix.mul_one]
    rw [h, diagonal_apply_eq]
    by_cases hc : c < hT.eigenvalues i
    · simp only [d, if_pos hc, Complex.one_re, mul_one]
      rw [max_eq_left (by linarith)]
    · simp only [d, if_neg hc, Complex.zero_re, mul_zero]
      rw [max_eq_right (by linarith)]

/-- Entrywise multiplication by a positive semidefinite matrix with unit diagonal does not increase
`tr (T - c)₊`. -/
theorem above_hadamard_le {T G : Matrix κ κ ℂ} (hT : T.IsHermitian) (hG : G.PosSemidef)
    (hd : ∀ i, G i i = 1) (hGT : (G.hadamard T).IsHermitian) (c : ℝ) :
    above hGT c ≤ above hT c := by
  obtain ⟨Γ, h0, h1, h⟩ := exists_trace_eq_above hGT c
  have e1 : (Γ * G.hadamard T).trace = ((Gᵀ.hadamard Γ) * T).trace := by
    simp only [Matrix.trace, diag_apply, mul_apply, hadamard_apply, transpose_apply]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    ring
  have e2 : Γ.trace = (Gᵀ.hadamard Γ).trace := by
    simp [Matrix.trace, hadamard_apply, hd]
  have e3 : 1 - Gᵀ.hadamard Γ = Gᵀ.hadamard (1 - Γ) := by
    ext i j
    simp only [Matrix.sub_apply, hadamard_apply, transpose_apply]
    by_cases hij : i = j
    · subst hij; simp [hd]
    · simp [one_apply_ne hij]
  rw [← h, e1, e2]
  refine trace_le_above hT (hG.transpose.hadamard h0) ?_ c
  rw [e3]
  exact hG.transpose.hadamard h1

/-- With `k` eigenvalues at least `γ`, lowering the level from `γ` to `c` adds at least
`k (γ - c)`. -/
theorem above_add_le {T : Matrix κ κ ℂ} (hT : T.IsHermitian) {γ c : ℝ} (hc : c ≤ γ) {k : ℕ}
    (hk : k ≤ #{i | γ ≤ hT.eigenvalues i}) :
    above hT γ + k * (γ - c) ≤ above hT c := by
  have h1 : (k : ℝ) * (γ - c) ≤ ∑ i, if γ ≤ hT.eigenvalues i then γ - c else 0 := by
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hk) (by linarith)
  refine (add_le_add_right h1 _).trans ?_
  rw [above, above, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  split_ifs with h
  · rw [max_eq_left (by linarith), max_eq_left (by linarith)]
    linarith
  · rw [add_zero]
    exact max_le_max (by linarith) le_rfl

/-- Counting: if `T ≥ γ` on the image of an injective family of `k` vectors, then `T` has `k`
eigenvalues at least `γ`. -/
theorem card_le_of_form {T : Matrix κ κ ℂ} (hT : T.IsHermitian) {γ : ℝ} {σ : Type*} [Fintype σ]
    (f : (σ → ℂ) →ₗ[ℂ] EuclideanSpace ℂ κ)
    (h : ∀ α, α ≠ 0 → f α ≠ 0 ∧ γ * ‖f α‖ ^ 2 ≤ (inner ℂ (f α) (act T (f α))).re) :
    Fintype.card σ ≤ #{i | γ ≤ hT.eigenvalues i} := by
  by_contra hlt
  push Not at hlt
  set U : Matrix κ κ ℂ := (hT.eigenvectorUnitary : Matrix κ κ ℂ) with hU
  let g : (σ → ℂ) →ₗ[ℂ] ({i // γ ≤ hT.eigenvalues i} → ℂ) :=
    { toFun := fun α i => (act Uᴴ (f α)).ofLp i.1
      map_add' := fun α β => by ext i; simp [act_add]
      map_smul' := fun c α => by ext i; simp [act_smul] }
  have hker : LinearMap.ker g ≠ ⊥ := by
    apply LinearMap.ker_ne_bot_of_finrank_lt
    rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card,
      Fintype.card_subtype]
    exact hlt
  obtain ⟨α, hα, hα0⟩ := (Submodule.ne_bot_iff _).mp hker
  obtain ⟨hx, hform⟩ := h α hα0
  set x := f α
  set w := act Uᴴ x with hw
  have hx' : x = act U w := by rw [hw, act_act, hU, unitary_mul', one_act]
  have hzero : ∀ i, γ ≤ hT.eigenvalues i → w.ofLp i = 0 := fun i hi =>
    congrFun (LinearMap.mem_ker.mp hα) ⟨i, hi⟩
  have hn : ‖x‖ ^ 2 = ∑ i, ‖w.ofLp i‖ ^ 2 := by
    rw [← EuclideanSpace.norm_sq_eq, ← inner_self_eq_norm_sq (𝕜 := ℂ) x,
      ← inner_self_eq_norm_sq (𝕜 := ℂ) w, hx', inner_act', act_act, hU, unitary_mul, one_act]
  have hq : (inner ℂ x (act T x)).re = ∑ i, hT.eigenvalues i * ‖w.ofLp i‖ ^ 2 := by
    have e : act T x = act U (act (diagonal fun i => (hT.eigenvalues i : ℂ)) w) := by
      rw [act_act, hw, act_act]
      conv_lhs => rw [spectral hT]
    rw [e, inner_act, ← hw, inner_eq, dotProduct, Complex.re_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [mulVec_diagonal, Pi.star_apply, Complex.star_def, mul_left_comm, Complex.re_ofReal_mul,
      mul_comm (starRingEnd ℂ _), Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  rw [hn, hq, mul_sum] at hform
  have hwne : ∃ i, w.ofLp i ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hx
    have : w = 0 := by ext i; exact hall i
    rw [hx', this]
    ext; simp [act]
  obtain ⟨i, hi⟩ := hwne
  refine absurd hform (not_le.mpr (sum_lt_sum (fun j _ => ?_) ⟨i, mem_univ _, ?_⟩))
  · by_cases hj : γ ≤ hT.eigenvalues j
    · simp [hzero j hj]
    · exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  · have hj : ¬γ ≤ hT.eigenvalues i := fun h' => hi (hzero i h')
    exact mul_lt_mul_of_pos_right (by linarith) (by positivity)

theorem above_zero {T : Matrix κ κ ℂ} (hT : T.PosSemidef) :
    above hT.isHermitian 0 = (T.trace).re := by
  rw [hT.isHermitian.trace_eq_sum_eigenvalues, above]
  simp only [sub_zero, Complex.coe_algebraMap, ← Complex.ofReal_sum, Complex.ofReal_re]
  exact sum_congr rfl fun i _ => max_eq_left (hT.eigenvalues_nonneg i)

end BlockJacobi
