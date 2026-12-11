import FivePointFuglede.Border

set_option autoImplicit false

/-!
# Fractional linear maps and conjugation

For `B = T(A)` with `T(z) = (a z + b) / (γ z + δ)` and `W = (γ A + δ)⁻¹`:
`BX - XB = Δ W (AX - XA) W` and `B*X - XB* = conj Δ W* (A*X - XA*) W*`, `Δ = a δ - b γ`.
Here `W* = U W` with a unitary `U` commuting with `A`, so `‖B*X - XB*‖ ≤ c ‖BX - XB‖`
follows from the same inequality for `A` and `WXW`. Conjugation: apply the inequality to `A*`
and `X*`.
-/

namespace FivePointFuglede

open ComplexConjugate
open scoped Matrix.Norms.L2Operator

/-- `T(z) - T(w) = Δ (z - w) / ((γ z + δ)(γ w + δ))` in operator form. -/
theorem mobius_commutator {R : Type*} [Ring R] [Algebra ℂ R] {A B N : R} {a b γ δ : ℂ}
    (hN : γ • A + δ • 1 = N) (h₁ : N * B = a • A + b • 1) (h₂ : B * N = a • A + b • 1)
    {W : R} (h₃ : W * N = 1) (h₄ : N * W = 1) (X : R) :
    B * X - X * B = (a * δ - b * γ) • (W * (A * X - X * A) * W) := by
  have e₁ : B = W * (a • A + b • 1) := by rw [← h₁, ← mul_assoc, h₃, one_mul]
  have e₂ : B = (a • A + b • 1) * W := by rw [← h₂, mul_assoc, h₄, mul_one]
  have e₃ : (a • A + b • 1) * X * N - N * X * (a • A + b • 1) =
      (a * δ - b * γ) • (A * X - X * A) := by
    rw [← hN]
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
      smul_sub, sub_smul, mul_assoc]
    module
  calc B * X - X * B = W * (a • A + b • 1) * X * (N * W) - (W * N) * X * (a • A + b • 1) * W := by
        rw [h₃, h₄, mul_one, one_mul, ← e₁]
        nth_rewrite 2 [e₂]
        simp only [mul_assoc]
    _ = W * ((a • A + b • 1) * X * N - N * X * (a • A + b • 1)) * W := by noncomm_ring
    _ = _ := by rw [e₃, mul_smul_comm, smul_mul_assoc]

theorem mobius_inv {a b γ δ z : ℂ} (hΔ : a * δ - b * γ ≠ 0) (hz : γ * z + δ ≠ 0) :
    -γ * mobius a b γ δ z + a ≠ 0 ∧ mobius δ (-b) (-γ) a (mobius a b γ δ z) = z := by
  have hw : mobius a b γ δ z * (γ * z + δ) = a * z + b := div_mul_cancel₀ _ hz
  have e : -γ * mobius a b γ δ z + a = (a * δ - b * γ) / (γ * z + δ) := by
    rw [eq_div_iff hz]; linear_combination -γ * hw
  have e₂ : δ * mobius a b γ δ z + -b = (a * δ - b * γ) * z / (γ * z + δ) := by
    rw [eq_div_iff hz]; linear_combination δ * hw
  have h : -γ * mobius a b γ δ z + a ≠ 0 := by rw [e]; exact div_ne_zero hΔ hz
  refine ⟨h, ?_⟩
  change (δ * mobius a b γ δ z + -b) / (-γ * mobius a b γ δ z + a) = z
  rw [e₂, e]
  field_simp

theorem mobius_inv_eval {a b γ δ x : ℂ} (hx : -γ * x + a ≠ 0) :
    γ * mobius δ (-b) (-γ) a x + δ = (a * δ - b * γ) / (-γ * x + a) ∧
      a * mobius δ (-b) (-γ) a x + b = (a * δ - b * γ) * x / (-γ * x + a) := by
  have hm : mobius δ (-b) (-γ) a x * (-γ * x + a) = δ * x + -b := div_mul_cancel₀ _ hx
  constructor
  · rw [eq_div_iff hx]; linear_combination γ * hm
  · rw [eq_div_iff hx]; linear_combination a * hm

/-- A constant for the eigenvalues in `S` is a constant for their image under a fractional linear
map defined on `S`. -/
theorem mobius_mem {S : Set ℂ} {a b γ δ : ℂ} {c : ℝ} {n : ℕ} (hΔ : a * δ - b * γ ≠ 0)
    (hS : ∀ z ∈ S, γ * z + δ ≠ 0) (hc : c ∈ spectrumConstants S n) :
    c ∈ spectrumConstants (mobius a b γ δ '' S) n := by
  intro B X hB hBS
  have hfin := spectrum_finite B
  have hw : ∀ w ∈ spectrum ℂ B, -γ * w + a ≠ 0 := by
    intro w hw
    obtain ⟨z, hz, rfl⟩ := hBS hw
    exact (mobius_inv hΔ (hS z hz)).1
  have hcont : ∀ f : ℂ → ℂ, ContinuousOn f (spectrum ℂ B) := fun f => hfin.continuousOn f
  have mul : ∀ f g : ℂ → ℂ, cfc f B * cfc g B = cfc (fun z => f z * g z) B :=
    fun f g => (cfc_mul f g B (hcont f) (hcont g)).symm
  have hid : cfc (fun z : ℂ => z) B = B := cfc_id' ℂ (a := B)
  have hlin : ∀ (u v : ℂ) (f : ℂ → ℂ), cfc (fun z => u * f z + v) B = u • cfc f B + v • 1 := by
    intro u v f
    rw [cfc_add (a := B) (fun z => u * f z) (fun _ => v) (hcont _) (hcont _),
      cfc_const_mul u f B (hcont f), cfc_const v B, Algebra.algebraMap_eq_smul_one]
  set f := mobius δ (-b) (-γ) a with hf
  set A := cfc f B with hAdef
  have hAS : spectrum ℂ A ⊆ S := by
    rw [hAdef, cfc_map_spectrum f B (hf := hcont f)]
    rintro _ ⟨w, hw, rfl⟩
    obtain ⟨z, hz, rfl⟩ := hBS hw
    rw [hf, (mobius_inv hΔ (hS z hz)).2]
    exact hz
  set r : ℂ → ℂ := fun w => (-γ * w + a) / (a * δ - b * γ) with hr
  set N := γ • A + δ • 1 with hN
  set W := cfc r B with hW
  have hNc : N = cfc (fun w => γ * f w + δ) B := by rw [hlin]
  have h₁ : N * B = a • A + b • 1 := by
    rw [hNc, ← hlin]
    conv_lhs => arg 2; rw [← hid]
    rw [mul]
    refine cfc_congr fun w hw' => ?_
    obtain ⟨e₁, e₂⟩ := mobius_inv_eval (b := b) (δ := δ) (hw w hw')
    simp only [hf, e₁, e₂]
    field_simp
  have hcomm : ∀ g : ℂ → ℂ, B * cfc g B = cfc g B * B := fun g => by
    have := (cfc_commute_cfc (fun z => z) g B).eq
    rwa [hid] at this
  have h₂ : B * N = a • A + b • 1 := by rw [hNc, hcomm, ← hNc, h₁]
  have h₃ : W * N = 1 := by
    rw [hNc, hW, mul, ← cfc_one ℂ B]
    refine cfc_congr fun w hw' => ?_
    obtain ⟨e₁, -⟩ := mobius_inv_eval (b := b) (δ := δ) (hw w hw')
    have hx : -(γ * w) + a ≠ 0 := by rw [← neg_mul]; exact hw w hw'
    simp only [hr, hf, e₁, Pi.one_apply]
    have hΔ' : a * δ - γ * b ≠ 0 := by rw [mul_comm γ]; exact hΔ
    field_simp [hx, hΔ, hΔ']
  have h₄ : N * W = 1 := by
    rw [hNc, hW, mul, ← cfc_one ℂ B]
    refine cfc_congr fun w hw' => ?_
    obtain ⟨e₁, -⟩ := mobius_inv_eval (b := b) (δ := δ) (hw w hw')
    have hx : -(γ * w) + a ≠ 0 := by rw [← neg_mul]; exact hw w hw'
    simp only [hr, hf, e₁, Pi.one_apply]
    have hΔ' : a * δ - γ * b ≠ 0 := by rw [mul_comm γ]; exact hΔ
    field_simp [hx, hΔ, hΔ']
  have key := mobius_commutator hN.symm h₁ h₂ h₃ h₄ X
  have hN' : conj γ • star A + conj δ • 1 = star N := by
    rw [hN, star_add, star_smul, star_smul, star_one]; rfl
  have h₁' : star N * star B = conj a • star A + conj b • 1 := by
    rw [← star_mul, h₂, star_add, star_smul, star_smul, star_one]; rfl
  have h₂' : star B * star N = conj a • star A + conj b • 1 := by
    rw [← star_mul, h₁, star_add, star_smul, star_smul, star_one]; rfl
  have h₃' : star W * star N = 1 := by rw [← star_mul, h₄, star_one]
  have h₄' : star N * star W = 1 := by rw [← star_mul, h₃, star_one]
  have keyS := mobius_commutator hN' h₁' h₂' h₃' h₄' X
  have hr0 : ∀ w ∈ spectrum ℂ B, r w ≠ 0 := fun w hw' => div_ne_zero (hw w hw') hΔ
  set U := cfc (fun w => star (r w) / r w) B with hU
  have hsW : star W = U * W := by
    rw [hW, ← cfc_star r B, hU, mul]
    exact cfc_congr fun w hw' => (div_mul_cancel₀ _ (hr0 w hw')).symm
  have hWU : U * W = W * U := (cfc_commute_cfc _ _ B).eq
  have nU : ‖U‖ ≤ 1 := norm_cfc_le zero_le_one fun w hw' => by
    rw [norm_div, norm_star, div_self (norm_ne_zero_iff.2 (hr0 w hw'))]
  have hWA : W * A = A * W := (cfc_commute_cfc _ _ B).eq
  have hWsA : W * star A = star A * W := by
    rw [hAdef, ← cfc_star f B]; exact (cfc_commute_cfc _ _ B).eq
  have rWA : ∀ Y, A * (W * Y) = W * (A * Y) := fun Y => by rw [← mul_assoc, ← hWA, mul_assoc]
  have rWsA : ∀ Y, star A * (W * Y) = W * (star A * Y) := fun Y => by
    rw [← mul_assoc, ← hWsA, mul_assoc]
  set Z := W * X * W with hZ
  have eZ : A * Z - Z * A = W * (A * X - X * A) * W := by
    simp only [hZ, mul_sub, sub_mul, mul_assoc, rWA, hWA]
  have eZs : star A * Z - Z * star A = W * (star A * X - X * star A) * W := by
    simp only [hZ, mul_sub, sub_mul, mul_assoc, rWsA, hWsA]
  have hc' := hc A Z inferInstance hAS
  calc ‖star B * X - X * star B‖
      = ‖a * δ - b * γ‖ * ‖U * (W * (star A * X - X * star A) * W) * U‖ := by
        rw [keyS, norm_smul, ← map_mul, ← map_mul, ← map_sub, Complex.norm_conj, hsW]
        nth_rewrite 2 [hWU]
        simp only [mul_assoc]
    _ ≤ ‖a * δ - b * γ‖ * ‖W * (star A * X - X * star A) * W‖ :=
        mul_le_mul_of_nonneg_left (norm_sandwich nU nU) (norm_nonneg _)
    _ = ‖a * δ - b * γ‖ * ‖star A * Z - Z * star A‖ := by rw [eZs]
    _ ≤ ‖a * δ - b * γ‖ * (c * ‖A * Z - Z * A‖) := mul_le_mul_of_nonneg_left hc' (norm_nonneg _)
    _ = c * ‖B * X - X * B‖ := by rw [key, eZ, norm_smul]; ring

/-- The constants of a set of eigenvalues are invariant under a fractional linear map defined on
the set. -/
theorem mobius_eq {S : Set ℂ} {a b γ δ : ℂ} {n : ℕ} (hΔ : a * δ - b * γ ≠ 0)
    (hS : ∀ z ∈ S, γ * z + δ ≠ 0) :
    spectrumConstants (mobius a b γ δ '' S) n = spectrumConstants S n := by
  refine Set.Subset.antisymm (fun c hc => ?_) fun c hc => mobius_mem hΔ hS hc
  have hΔ' : δ * a - -b * -γ ≠ 0 := by
    intro h; apply hΔ; linear_combination h
  have hS' : ∀ w ∈ mobius a b γ δ '' S, -γ * w + a ≠ 0 := by
    rintro _ ⟨z, hz, rfl⟩
    exact (mobius_inv hΔ (hS z hz)).1
  have h := mobius_mem hΔ' hS' hc
  have e : mobius δ (-b) (-γ) a '' (mobius a b γ δ '' S) = S := by
    rw [Set.image_image]
    conv_rhs => rw [← Set.image_id S]
    exact Set.image_congr fun z hz => (mobius_inv hΔ (hS z hz)).2
  rwa [e] at h

/-- A constant for the eigenvalues in `S` is a constant for their conjugates: apply it to `A*`
and `X*`. -/
theorem conj_mem {S : Set ℂ} {c : ℝ} {n : ℕ} (hc : c ∈ spectrumConstants S n) :
    c ∈ spectrumConstants (conj '' S) n := by
  intro B X hB hBS
  have hfin := spectrum_finite B
  have hsub : spectrum ℂ (star B) ⊆ S := by
    rw [← cfc_star_id (R := ℂ) (a := B), cfc_map_spectrum (fun z : ℂ => star z) B
      (hf := hfin.continuousOn _)]
    rintro _ ⟨w, hw, rfl⟩
    obtain ⟨z, hz, rfl⟩ := hBS hw
    simpa using hz
  have h := hc (star B) (star X) inferInstance hsub
  have e₁ : star (star B) * star X - star X * star (star B) = -star (star B * X - X * star B) := by
    simp only [star_star, star_sub, star_mul, neg_sub]
  have e₂ : star B * star X - star X * star B = -star (B * X - X * B) := by
    simp only [star_sub, star_mul, neg_sub]
  rwa [e₁, e₂, norm_neg, norm_neg, norm_star, norm_star] at h

theorem conj_eq (S : Set ℂ) (n : ℕ) : spectrumConstants (conj '' S) n = spectrumConstants S n := by
  refine Set.Subset.antisymm (fun c hc => ?_) fun c hc => conj_mem hc
  have h := conj_mem hc
  rwa [Set.image_image, Set.image_congr (g := id) (fun z _ => Complex.conj_conj z),
    Set.image_id] at h

end FivePointFuglede
