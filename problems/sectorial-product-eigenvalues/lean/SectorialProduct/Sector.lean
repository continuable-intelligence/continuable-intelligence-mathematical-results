import SectorialProduct.Spectrum

set_option autoImplicit false

/-!
# Normal form of a sectorial matrix and the two inequalities

A sectorial matrix is `A = S * Z * S` with `S` Hermitian, `S * S = Re A` and `Z` unitarily similar
to a diagonal matrix with entries `1 + i ℓ`, `|ℓ| ≤ tan α` (F. Zhang, *A matrix decomposition and
its applications*, Corollary 2).
-/

namespace SectorialProduct

open Matrix Real
open scoped Matrix.Norms.L2Operator

variable {n : ℕ}

lemma hermitianPart_isHermitian (A : Matrix (Fin n) (Fin n) ℂ) : (hermitianPart A).IsHermitian := by
  rw [IsHermitian, hermitianPart, conjTranspose_smul, conjTranspose_add,
    conjTranspose_conjTranspose, add_comm]
  simp

lemma form_column (A P : Matrix (Fin n) (Fin n) ℂ) (j : Fin n) :
    star (fun i => P i j) ⬝ᵥ A *ᵥ (fun i => P i j) = (Pᴴ * A * P) j j := by
  rw [Matrix.mul_assoc, mul_apply]
  rfl

lemma form_conjTranspose (A : Matrix (Fin n) (Fin n) ℂ) (x : Fin n → ℂ) :
    star x ⬝ᵥ Aᴴ *ᵥ x = star (star x ⬝ᵥ A *ᵥ x) := by
  rw [star_dotProduct, star_mulVec, ← dotProduct_mulVec, conjTranspose_conjTranspose]

lemma form_hermitianPart (A : Matrix (Fin n) (Fin n) ℂ) (x : Fin n → ℂ) :
    star x ⬝ᵥ hermitianPart A *ᵥ x = ((star x ⬝ᵥ A *ᵥ x).re : ℂ) := by
  rw [hermitianPart, smul_mulVec, add_mulVec, dotProduct_smul, dotProduct_add, form_conjTranspose,
    Complex.star_def, Complex.add_conj]
  simp

/-- The numerical range of the adjoint lies in the same sector. -/
lemma Sector.conjTranspose {α : ℝ} {A : Matrix (Fin n) (Fin n) ℂ} (hA : Sector α A) :
    Sector α Aᴴ := by
  intro x hx
  rw [form_conjTranspose]
  simpa using hA x hx

lemma hermitianPart_conjTranspose (A : Matrix (Fin n) (Fin n) ℂ) :
    hermitianPart Aᴴ = hermitianPart A := by
  rw [hermitianPart, hermitianPart, conjTranspose_conjTranspose, add_comm]

lemma isHermitian_conj {R K : Matrix (Fin n) (Fin n) ℂ} (hR : Rᴴ = R) (hK : Kᴴ = K) :
    (R * K * R).IsHermitian := by
  rw [IsHermitian, conjTranspose_mul, conjTranspose_mul, hR, hK, Matrix.mul_assoc]

/-- The normal form `A = S * Z * S`, `Z = V * diag (1 + i ℓ) * Vᴴ`. -/
theorem Sector.exists_factor {α : ℝ} {A : Matrix (Fin n) (Fin n) ℂ} (hA : Sector α A) :
    ∃ (S V : Matrix (Fin n) (Fin n) ℂ) (l : Fin n → ℝ), Sᴴ = S ∧ S * S = hermitianPart A ∧
      S.det ≠ 0 ∧ Vᴴ * V = 1 ∧ (∀ i, |l i| ≤ tan α) ∧
      A = S * (V * diagonal (fun i => 1 + (l i : ℂ) * Complex.I) * Vᴴ) * S := by
  have hH := hermitianPart_isHermitian A
  obtain ⟨U, hU, hd⟩ := exists_unitary_diagonal hH
  have hU' : U * Uᴴ = 1 := mul_eq_one_comm.mp hU
  set μ := hH.eigenvalues
  have hμ : ∀ i, 0 < μ i := by
    intro i
    have h1 := form_column (hermitianPart A) U i
    rw [form_hermitianPart] at h1
    have h2 : Uᴴ * hermitianPart A * U = diagonal fun i => (μ i : ℂ) := by
      rw [hd, show Uᴴ * (U * diagonal (fun i => (μ i : ℂ)) * Uᴴ) * U =
        (Uᴴ * U) * diagonal (fun i => (μ i : ℂ)) * (Uᴴ * U) by simp only [Matrix.mul_assoc], hU,
        Matrix.one_mul, Matrix.mul_one]
    rw [h2, diagonal_apply_eq] at h1
    have h3 := Complex.ofReal_injective h1
    rw [← h3]
    refine (hA _ ?_).1
    intro h0
    have := congrFun (congrFun hU i) i
    rw [mul_apply] at this
    simp [fun k => congrFun h0 k] at this
  set S := U * diagonal (fun i => ((√(μ i) : ℝ) : ℂ)) * Uᴴ with hSdef
  set R := U * diagonal (fun i => (((√(μ i))⁻¹ : ℝ) : ℂ)) * Uᴴ with hRdef
  have hS : Sᴴ = S := by
    simp only [hSdef, conjTranspose_mul, conjTranspose_conjTranspose, diagonal_conjTranspose,
      Matrix.mul_assoc]
    congr 3
    ext i
    simp
  have hR : Rᴴ = R := by
    simp only [hRdef, conjTranspose_mul, conjTranspose_conjTranspose, diagonal_conjTranspose,
      Matrix.mul_assoc]
    congr 3
    ext i
    simp
  have hmul : ∀ a b : Fin n → ℂ, (U * diagonal a * Uᴴ) * (U * diagonal b * Uᴴ) =
      U * diagonal (fun i => a i * b i) * Uᴴ := by
    intro a b
    rw [← diagonal_mul_diagonal, show (U * diagonal a * Uᴴ) * (U * diagonal b * Uᴴ) =
      U * diagonal a * (Uᴴ * U) * diagonal b * Uᴴ by simp only [Matrix.mul_assoc], hU,
      Matrix.mul_one]
    simp only [Matrix.mul_assoc]
  have hSS : S * S = hermitianPart A := by
    rw [hSdef, hmul, hd]
    congr 3
    ext i
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hμ i).le]
  have hSR : S * R = 1 := by
    rw [hSdef, hRdef, hmul]
    have : (fun i => ((√(μ i) : ℝ) : ℂ) * (((√(μ i))⁻¹ : ℝ) : ℂ)) = fun _ => 1 := by
      ext i
      rw [← Complex.ofReal_mul, mul_inv_cancel₀ (Real.sqrt_pos.mpr (hμ i)).ne', Complex.ofReal_one]
    rw [this, diagonal_one, Matrix.mul_one, hU']
  have hRS : R * S = 1 := mul_eq_one_comm.mp hSR
  -- the Hermitian matrix `L` with `A = S (1 + i L) S`
  set K : Matrix (Fin n) (Fin n) ℂ := (-Complex.I / 2) • (A - Aᴴ) with hK
  have hKH : Kᴴ = K := by
    rw [hK, conjTranspose_smul, conjTranspose_sub, conjTranspose_conjTranspose, ← neg_sub A Aᴴ,
      smul_neg, ← neg_smul]
    congr 1
    simp [neg_div]
  have hAK : A = hermitianPart A + Complex.I • K := by
    rw [hermitianPart, hK, smul_smul, show Complex.I * (-Complex.I / 2) = 1 / 2 by
      rw [mul_div_assoc', mul_neg, Complex.I_mul_I, neg_neg]]
    rw [← smul_add, add_add_sub_cancel, ← two_smul ℂ A, smul_smul]
    norm_num
  set L := R * K * R with hL
  have hLH : L.IsHermitian := isHermitian_conj hR hKH
  obtain ⟨V, hV, hl⟩ := exists_unitary_diagonal hLH
  have hV' : V * Vᴴ = 1 := mul_eq_one_comm.mp hV
  set l := hLH.eigenvalues
  have hZ : V * diagonal (fun i => 1 + (l i : ℂ) * Complex.I) * Vᴴ = 1 + Complex.I • L := by
    rw [hl, ← hV', ← smul_mul_assoc, ← mul_smul_comm, ← add_mul]
    congr 1
    nth_rewrite 2 [← Matrix.mul_one V]
    rw [← Matrix.mul_add]
    congr 1
    ext i j
    by_cases h : i = j
    · subst h
      simp [mul_comm]
    · simp [h]
  have hA' : A = S * (1 + Complex.I • L) * S := by
    rw [Matrix.mul_add, Matrix.mul_one, Matrix.add_mul, hSS, mul_smul_comm, smul_mul_assoc, hL,
      show S * (R * K * R) * S = (S * R) * K * (R * S) by simp only [Matrix.mul_assoc], hSR, hRS,
      Matrix.one_mul, Matrix.mul_one]
    exact hAK
  refine ⟨S, V, l, hS, hSS, ?_, hV, fun i => ?_, by rw [hZ]; exact hA'⟩
  · intro h0
    have := congrArg det hSR
    rw [det_mul, h0, zero_mul, det_one] at this
    exact zero_ne_one this
  · have h1 := form_column A (R * V) i
    have h2 : (R * V)ᴴ * A * (R * V) = diagonal fun i => 1 + (l i : ℂ) * Complex.I := by
      rw [conjTranspose_mul, hR]
      nth_rewrite 1 [hA']
      rw [← hZ, show Vᴴ * R * (S * (V * diagonal (fun i => 1 + (l i : ℂ) * Complex.I) * Vᴴ) * S) *
        (R * V) = Vᴴ * (R * S) * V * diagonal (fun i => 1 + (l i : ℂ) * Complex.I) *
        (Vᴴ * (S * R) * V) by simp only [Matrix.mul_assoc], hRS, hSR, Matrix.mul_one, hV,
        Matrix.one_mul, Matrix.mul_one]
    rw [h2, diagonal_apply_eq] at h1
    have hne : (fun k => (R * V) k i) ≠ 0 := by
      intro h0
      rw [h0] at h1
      have := congrArg Complex.re h1
      simp at this
    have h3 := (hA _ hne).2
    rw [h1] at h3
    simpa using h3

/-! ## The factors `1 + i ℓ` -/

lemma norm_one_add_le {α l : ℝ} (h0 : 0 ≤ α) (h1 : α < π / 2) (hl : |l| ≤ tan α) :
    ‖1 + (l : ℂ) * Complex.I‖ ≤ (cos α)⁻¹ := by
  have hc : 0 < cos α := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], h1⟩
  rw [← Real.sqrt_sq (inv_pos.mpr hc).le, Complex.norm_def]
  refine Real.sqrt_le_sqrt ?_
  have h2 : l ^ 2 ≤ tan α ^ 2 := sq_le_sq' (abs_le.mp hl).1 (abs_le.mp hl).2
  have h3 : (cos α)⁻¹ ^ 2 = 1 + tan α ^ 2 := by
    rw [tan_eq_sin_div_cos]
    field_simp
    linarith [sin_sq_add_cos_sq α]
  rw [h3, Complex.normSq_apply]
  simp
  nlinarith

lemma one_le_norm_one_add (l : ℝ) : 1 ≤ ‖1 + (l : ℂ) * Complex.I‖ := by
  have h := Complex.abs_re_le_norm (1 + (l : ℂ) * Complex.I)
  simpa using h

variable {α β : ℝ} {A B : Matrix (Fin n) (Fin n) ℂ}

lemma Sector.det_ne_zero (hA : Sector α A) : A.det ≠ 0 := by
  intro h
  obtain ⟨v, hv, hAv⟩ := exists_mulVec_eq_zero_iff.mpr h
  have := (hA v hv).1
  rw [hAv] at this
  simp at this

/-- The normal form with the two bounds of the compounds of the normal factor. -/
theorem Sector.exists_factor_norm (h0 : 0 ≤ α) (h1 : α < π / 2) (hA : Sector α A) :
    ∃ S Z : Matrix (Fin n) (Fin n) ℂ, Sᴴ = S ∧ S * S = hermitianPart A ∧
      S.det ≠ 0 ∧ A = S * Z * S ∧
      ∀ k, ‖wedgeMatrix k Z‖ ≤ (cos α)⁻¹ ^ k ∧ ‖wedgeMatrix k Z‖ ≤ ‖Z.det‖ := by
  have hc : 0 < cos α := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], h1⟩
  obtain ⟨S, V, l, hS, hSS, hdet, hV, hl, hZ⟩ := hA.exists_factor
  refine ⟨S, _, hS, hSS, hdet, hZ, fun k => ⟨?_, ?_⟩⟩
  · refine norm_wedge_conj_diagonal_le hV rfl (pow_nonneg (inv_pos.mpr hc).le k) fun I hI => ?_
    calc ∏ i ∈ I, ‖1 + (l i : ℂ) * Complex.I‖ ≤ ∏ _i ∈ I, (cos α)⁻¹ :=
          Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun i _ => norm_one_add_le h0 h1 (hl i)
      _ = (cos α)⁻¹ ^ k := by rw [Finset.prod_const, hI]
  · have hd : ‖(V * diagonal (fun i => 1 + (l i : ℂ) * Complex.I) * Vᴴ).det‖ =
        ∏ i, ‖1 + (l i : ℂ) * Complex.I‖ := by
      rw [det_mul, mul_comm, ← det_mul, ← Matrix.mul_assoc, hV, Matrix.one_mul, det_diagonal,
        norm_prod]
    rw [hd]
    refine norm_wedge_conj_diagonal_le hV rfl
      (Finset.prod_nonneg fun _ _ => norm_nonneg _) fun I _ => ?_
    rw [← Finset.prod_mul_prod_compl I]
    refine le_mul_of_one_le_right (Finset.prod_nonneg fun _ _ => norm_nonneg _) ?_
    calc (1 : ℝ) = ∏ _i ∈ Iᶜ, (1 : ℝ) := by simp
      _ ≤ _ := Finset.prod_le_prod (fun _ _ => zero_le_one) fun i _ => one_le_norm_one_add (l i)

/-- The comparison of the compounds behind the two inequalities. -/
theorem largest_mul_le {k : ℕ} (hk : k ≤ n) {S Z T W : Matrix (Fin n) (Fin n) ℂ} (hS : Sᴴ = S)
    (hT : Tᴴ = T) :
    largest k ((S * Z * S) * (T * W * T)) ≤
      ‖wedgeMatrix k Z‖ * ‖wedgeMatrix k W‖ * largest k ((S * S) * (T * T)) := by
  have h1 : ((S * Z * S) * (T * W * T)).charpoly = (Z * (S * T) * W * (T * S)).charpoly := by
    rw [show (S * Z * S) * (T * W * T) = S * (Z * S * T * W * T) by simp only [Matrix.mul_assoc],
      charpoly_mul_comm]
    simp only [Matrix.mul_assoc]
  have h2 : ((S * S) * (T * T)).charpoly = ((T * S)ᴴ * (T * S)).charpoly := by
    rw [conjTranspose_mul, hS, hT, Matrix.mul_assoc, charpoly_mul_comm]
    simp only [Matrix.mul_assoc]
  have h3 : ‖wedgeMatrix k (S * T)‖ = ‖wedgeMatrix k (T * S)‖ := by
    rw [← wedge_conjTranspose k (T * S), conjTranspose_mul, hS, hT]
  rw [largest_congr h1, largest_congr h2,
    ← norm_wedge_eq_largest hk (isHermitian_conjTranspose_mul_self (T * S)),
    wedge_conjTranspose_mul_self]
  calc largest k (Z * (S * T) * W * (T * S)) ≤ ‖wedgeMatrix k (Z * (S * T) * W * (T * S))‖ :=
        largest_le_norm_wedge hk _
    _ ≤ ‖wedgeMatrix k Z‖ * ‖wedgeMatrix k (S * T)‖ * ‖wedgeMatrix k W‖ *
          ‖wedgeMatrix k (T * S)‖ := by
        refine (wedge_mul_le k _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
        refine (wedge_mul_le k _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
        exact wedge_mul_le k _ _
    _ = _ := by rw [h3]; ring

variable (hα0 : 0 ≤ α) (hα1 : α < π / 2) (hβ0 : 0 ≤ β) (hβ1 : β < π / 2)

include hα0 hα1 hβ0 hβ1

/-- Products of the `k` largest moduli of eigenvalues. -/
theorem largest_le {k : ℕ} (hk : k ≤ n) (hA : Sector α A) (hB : Sector β B) :
    largest k (A * B) ≤
      (cos α * cos β)⁻¹ ^ k * largest k (hermitianPart A * hermitianPart B) := by
  have hcα : 0 < cos α := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], hα1⟩
  obtain ⟨S, Z, hS, hSS, -, hAZ, hZ⟩ := hA.exists_factor_norm hα0 hα1
  obtain ⟨T, W, hT, hTT, -, hBW, hW⟩ := hB.exists_factor_norm hβ0 hβ1
  have h := largest_mul_le hk (Z := Z) (W := W) hS hT
  rw [← hAZ, ← hBW, hSS, hTT] at h
  refine h.trans ?_
  rw [mul_inv, mul_pow]
  have h0 := largest_nonneg k (hermitianPart A * hermitianPart B)
  have h1 := (hZ k).1
  have h2 := (hW k).1
  gcongr

omit hα0 hα1 hβ0 hβ1 in
lemma det_factor {S Z : Matrix (Fin n) (Fin n) ℂ} :
    ‖(S * Z * S).det‖ = ‖Z.det‖ * ‖(S * S).det‖ := by
  simp only [det_mul, norm_mul]
  ring

/-- Products of the `k` smallest moduli of eigenvalues. -/
theorem smallest_le {k : ℕ} (hA : Sector α A) (hB : Sector β B) :
    smallest k (hermitianPart A * hermitianPart B) ≤ smallest k (A * B) := by
  obtain ⟨S, Z, hS, hSS, hSd, hAZ, hZ⟩ := hA.exists_factor_norm hα0 hα1
  obtain ⟨T, W, hT, hTT, hTd, hBW, hW⟩ := hB.exists_factor_norm hβ0 hβ1
  have h := largest_mul_le (Nat.sub_le n k) (Z := Z) (W := W) hS hT
  rw [← hAZ, ← hBW, hSS, hTT] at h
  have h1 := largest_mul_smallest k (A * B)
  have h2 := largest_mul_smallest k (hermitianPart A * hermitianPart B)
  have hdet : ‖(A * B).det‖ =
      ‖Z.det‖ * ‖W.det‖ * ‖(hermitianPart A * hermitianPart B).det‖ := by
    rw [det_mul, norm_mul, hAZ, hBW, det_factor, det_factor, ← hAZ, ← hBW, hSS, hTT, det_mul,
      norm_mul]
    ring
  have hHG : 0 < ‖(hermitianPart A * hermitianPart B).det‖ := by
    rw [norm_pos_iff, det_mul, ← hSS, ← hTT, det_mul, det_mul]
    exact mul_ne_zero (mul_ne_zero hSd hSd) (mul_ne_zero hTd hTd)
  set p := largest (n - k) (hermitianPart A * hermitianPart B)
  set q := smallest k (hermitianPart A * hermitianPart B)
  set p' := largest (n - k) (A * B)
  set q' := smallest k (A * B)
  have hp0 : 0 < p := by
    have : p ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at h2
      exact hHG.ne h2
    exact lt_of_le_of_ne (largest_nonneg _ _) this.symm
  have hZ0 : 0 < ‖Z.det‖ * ‖W.det‖ := by
    have hz : ‖wedgeMatrix 0 Z‖ ≤ ‖Z.det‖ := (hZ 0).2
    have hw : ‖wedgeMatrix 0 W‖ ≤ ‖W.det‖ := (hW 0).2
    have e : ∀ M : Matrix (Fin n) (Fin n) ℂ, 1 ≤ ‖wedgeMatrix 0 M‖ := fun M => by
      have := largest_le_norm_wedge (Nat.zero_le n) M
      simpa [largest] using this
    exact mul_pos (zero_lt_one.trans_le ((e Z).trans hz)) (zero_lt_one.trans_le ((e W).trans hw))
  have hp' : p' ≤ ‖Z.det‖ * ‖W.det‖ * p := by
    refine h.trans ?_
    have h3 := (hZ (n - k)).2
    have h4 := (hW (n - k)).2
    gcongr
  have hq' : 0 ≤ q' := smallest_nonneg _ _
  rw [hdet, ← h2] at h1
  have h5 : ‖Z.det‖ * ‖W.det‖ * p * q ≤ ‖Z.det‖ * ‖W.det‖ * p * q' := by
    calc ‖Z.det‖ * ‖W.det‖ * p * q = p' * q' := by rw [h1, mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_right hp' hq'
  exact le_of_mul_le_mul_left h5 (mul_pos hZ0 hp0)

end SectorialProduct
