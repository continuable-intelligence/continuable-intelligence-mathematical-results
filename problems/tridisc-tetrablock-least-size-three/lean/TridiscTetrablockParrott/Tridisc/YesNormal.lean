import TridiscTetrablockParrott.Tridisc.YesSpectrum

/-!
# Positivity in the `C*`-algebra of a commuting normal tuple

* `re_inner_nonneg`: a self-adjoint element of `starAlg N` whose values at all characters have
  nonnegative real part is a positive operator (Gelfand transform, no square roots).
* `re_inner_two_nonneg`: a `2 × 2` matrix `[[a, b], [b*, c]]` over `starAlg N` which is a positive
  semidefinite scalar matrix at every character is a positive operator on `L ⊕ L` (Schur
  complement with `(a + ε)⁻¹`, `ε → 0`).
-/

set_option autoImplicit false

open Set
open scoped ComplexConjugate InnerProductSpace

namespace TridiscTetrablockParrott.Tridisc

universe u

variable {d : ℕ} {L : Type u} [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
variable {N : Fin d → (L →L[ℂ] L)}

/-- A character as a `⋆`-homomorphism. -/
noncomputable def charHom (φ : WeakDual.characterSpace ℂ (starAlg N)) : starAlg N →⋆ₐ[ℂ] ℂ :=
  { WeakDual.CharacterSpace.toAlgHom φ with map_star' := fun a => map_star φ a }

theorem re_inner_nonneg (hc : ∀ i j, Commute (N i) (N j)) (hn : ∀ i, IsStarNormal (N i))
    (h : starAlg N) (hsa : IsSelfAdjoint h) (hpos : ∀ ψ : starAlg N →⋆ₐ[ℂ] ℂ, 0 ≤ (ψ h).re)
    (y : L) : 0 ≤ (⟪y, (h : L →L[ℂ] L) y⟫_ℂ).re := by
  let _ : CommCStarAlgebra (starAlg N) := commStarAlg hc hn
  set M : ℝ := ‖h‖
  have hiso := (gelfandTransform_isometry (starAlg N)).norm_map_of_map_zero (map_zero _)
  let h' : starAlg N := (M : ℂ) • 1 - h
  have hh' : ‖h'‖ ≤ M := by
    rw [← hiso h', ContinuousMap.norm_le _ (norm_nonneg _)]
    intro φ
    change ‖φ h'‖ ≤ M
    have hreal : (φ h).im = 0 := by
      have e : charHom φ (star h) = conj (charHom φ h) := map_star _ _
      rw [hsa.star_eq] at e
      exact Complex.conj_eq_iff_im.1 e.symm
    have hle : ‖φ h‖ ≤ M := by
      calc ‖φ h‖ = ‖WeakDual.gelfandTransform ℂ (starAlg N) h φ‖ := rfl
        _ ≤ ‖WeakDual.gelfandTransform ℂ (starAlg N) h‖ := ContinuousMap.norm_coe_le_norm _ φ
        _ = M := hiso h
    have h0 : 0 ≤ (φ h).re := hpos (charHom φ)
    have hφ : φ h' = (M : ℂ) - φ h := by
      change charHom φ h' = (M : ℂ) - charHom φ h
      rw [map_sub, map_smul, map_one, smul_eq_mul, mul_one]
    have hre : φ h = ((φ h).re : ℂ) := Complex.ext rfl (by simp [hreal])
    have hreM : (φ h).re ≤ M := (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans hle)
    rw [hφ, hre, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  have hcoe : ((h' : starAlg N) : L →L[ℂ] L) = (M : ℂ) • 1 - (h : L →L[ℂ] L) := rfl
  have e : (⟪y, (h' : L →L[ℂ] L) y⟫_ℂ).re = M * ‖y‖ ^ 2 - (⟪y, (h : L →L[ℂ] L) y⟫_ℂ).re := by
    rw [hcoe, sub_apply, inner_sub_right, smul_apply, one_apply_eq_self, inner_smul_right,
      inner_self_eq_norm_sq_to_K]
    simp [← Complex.ofReal_pow]
  have hb : (⟪y, (h' : L →L[ℂ] L) y⟫_ℂ).re ≤ M * ‖y‖ ^ 2 := by
    refine (Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
    have h1 : ‖(h' : L →L[ℂ] L) y‖ ≤ ‖h'‖ * ‖y‖ := (h' : L →L[ℂ] L).le_opNorm y
    have h2 : ‖y‖ * ‖(h' : L →L[ℂ] L) y‖ ≤ ‖y‖ * (M * ‖y‖) :=
      mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_right hh' (norm_nonneg _)))
        (norm_nonneg _)
    nlinarith [h2]
  linarith

/-- Values of a character on a self-adjoint element are real. -/
theorem charHom_real (ψ : starAlg N →⋆ₐ[ℂ] ℂ) {h : starAlg N} (hsa : IsSelfAdjoint h) :
    ψ h = ((ψ h).re : ℂ) := by
  have e : ψ (star h) = conj (ψ h) := map_star _ _
  rw [hsa.star_eq] at e
  exact Complex.ext rfl (by simp [Complex.conj_eq_iff_im.1 e.symm])

/-- **The `2 × 2` Schur argument.** If at every character `ψ` the scalar matrix
`[[ψ a, ψ b], [conj (ψ b), ψ c]]` is positive semidefinite (in the form `ψ a ≥ 0` and
`ψ a |x|² + 2 Re (x̄ ψ b) + ψ c ≥ 0` for all `x`), then
`Re (⟪y₀, a y₀⟫ + ⟪y₀, b y₁⟫ + ⟪y₁, b* y₀⟫ + ⟪y₁, c y₁⟫) ≥ 0`. -/
theorem re_inner_two_nonneg (hc : ∀ i j, Commute (N i) (N j)) (hn : ∀ i, IsStarNormal (N i))
    (a b c : starAlg N) (ha : IsSelfAdjoint a) (hcc : IsSelfAdjoint c)
    (ha0 : ∀ ψ : starAlg N →⋆ₐ[ℂ] ℂ, 0 ≤ (ψ a).re)
    (hq : ∀ (ψ : starAlg N →⋆ₐ[ℂ] ℂ) (x : ℂ),
      0 ≤ (ψ a).re * ‖x‖ ^ 2 + 2 * (conj x * ψ b).re + (ψ c).re)
    (y0 y1 : L) :
    0 ≤ (⟪y0, (a : L →L[ℂ] L) y0⟫_ℂ + ⟪y0, (b : L →L[ℂ] L) y1⟫_ℂ +
      ⟪y1, (star b : L →L[ℂ] L) y0⟫_ℂ + ⟪y1, (c : L →L[ℂ] L) y1⟫_ℂ).re := by
  let _ : CommCStarAlgebra (starAlg N) := commStarAlg hc hn
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  set n : ℝ := ‖y0‖ ^ 2 + ‖y1‖ ^ 2
  have hn0 : 0 ≤ n := by positivity
  set ε : ℝ := δ / (n + 1)
  have hε : 0 < ε := div_pos hδ (by positivity)
  have hεn : ε * n ≤ δ := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  set aε : starAlg N := a + (ε : ℂ) • 1
  have him : ∀ ψ : starAlg N →⋆ₐ[ℂ] ℂ, (ψ a).im = 0 := fun ψ => by
    rw [charHom_real ψ ha]; simp
  have hψaε : ∀ ψ : starAlg N →⋆ₐ[ℂ] ℂ, ψ aε = (((ψ a).re + ε : ℝ) : ℂ) := fun ψ => by
    rw [show ψ aε = ψ a + (ε : ℂ) by
      simp only [aε, map_add, map_smul, map_one, smul_eq_mul, mul_one]]
    apply Complex.ext <;> simp [him ψ]
  have hu : IsUnit aε := by
    have hU : IsUnit (gelfandStarTransform (starAlg N) aε) := by
      rw [ContinuousMap.isUnit_iff_forall_ne_zero]
      intro φ
      change charHom φ aε ≠ 0
      rw [hψaε, Complex.ofReal_ne_zero]
      linarith [ha0 (charHom φ)]
    simpa using hU.map (gelfandStarTransform (starAlg N)).symm
  obtain ⟨g, hg1, hg2⟩ : ∃ g : starAlg N, aε * g = 1 ∧ g * aε = 1 :=
    ⟨↑hu.unit⁻¹, hu.mul_val_inv, hu.val_inv_mul⟩
  have haε : star aε = aε := by
    simp only [aε, star_add, star_smul, star_one, ha.star_eq, Complex.star_def,
      Complex.conj_ofReal]
  have hgs : star g = g := by
    have h1 : aε * star g = 1 := by
      have := congrArg star hg2
      rwa [star_mul, haε, star_one] at this
    calc star g = (g * aε) * star g := by rw [hg2, one_mul]
      _ = g := by rw [mul_assoc, h1, mul_one]
  set s : starAlg N := c + (ε : ℂ) • 1 - star b * g * b
  have hssa : IsSelfAdjoint s := by
    simp only [IsSelfAdjoint, s, star_sub, star_add, star_smul, star_one, hcc.star_eq,
      Complex.star_def, Complex.conj_ofReal, star_mul, star_star, hgs, mul_assoc]
  have hψg : ∀ ψ : starAlg N →⋆ₐ[ℂ] ℂ, ψ g = ((((ψ a).re + ε)⁻¹ : ℝ) : ℂ) := fun ψ => by
    have h1 := congrArg ψ hg1
    rw [map_mul, map_one, hψaε] at h1
    have hne : (((ψ a).re + ε : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (by linarith [ha0 ψ])
    rw [Complex.ofReal_inv]
    exact eq_inv_of_mul_eq_one_right h1
  have hspos : ∀ ψ : starAlg N →⋆ₐ[ℂ] ℂ, 0 ≤ (ψ s).re := fun ψ => by
    have hra := ha0 ψ
    have hpos : 0 < (ψ a).re + ε := by linarith
    have hx := hq ψ (-(ψ b / (((ψ a).re + ε : ℝ) : ℂ)))
    have hb2 : conj (ψ b) * ψ b = ((‖ψ b‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.conj_mul']; push_cast; ring
    have hs : ψ s = (((ψ c).re + ε - ‖ψ b‖ ^ 2 * ((ψ a).re + ε)⁻¹ : ℝ) : ℂ) := by
      simp only [s, map_sub, map_add, map_smul, map_one, map_mul, map_star, hψg, smul_eq_mul,
        mul_one, Complex.star_def]
      rw [show conj (ψ b) * ((((ψ a).re + ε)⁻¹ : ℝ) : ℂ) * ψ b =
          conj (ψ b) * ψ b * ((((ψ a).re + ε)⁻¹ : ℝ) : ℂ) by ring, hb2]
      nth_rewrite 1 [charHom_real ψ hcc]
      push_cast
      ring
    rw [hs, Complex.ofReal_re]
    have e1 : ‖-(ψ b / (((ψ a).re + ε : ℝ) : ℂ))‖ ^ 2 = ‖ψ b‖ ^ 2 / ((ψ a).re + ε) ^ 2 := by
      rw [norm_neg, norm_div, Complex.norm_real, Real.norm_of_nonneg hpos.le, div_pow]
    have e2 : (conj (-(ψ b / (((ψ a).re + ε : ℝ) : ℂ))) * ψ b).re =
        -(‖ψ b‖ ^ 2 / ((ψ a).re + ε)) := by
      rw [map_neg, map_div₀, Complex.conj_ofReal, neg_mul, div_mul_eq_mul_div, hb2,
        Complex.neg_re, ← Complex.ofReal_div, Complex.ofReal_re]
    rw [e1, e2] at hx
    have hB : 0 ≤ ‖ψ b‖ ^ 2 := sq_nonneg _
    have ht0 : 0 ≤ ‖ψ b‖ ^ 2 / ((ψ a).re + ε) := div_nonneg hB hpos.le
    have h1 : (ψ a).re * (‖ψ b‖ ^ 2 / ((ψ a).re + ε) ^ 2) ≤ ‖ψ b‖ ^ 2 / ((ψ a).re + ε) := by
      rw [show (ψ a).re * (‖ψ b‖ ^ 2 / ((ψ a).re + ε) ^ 2) =
          ‖ψ b‖ ^ 2 / ((ψ a).re + ε) * ((ψ a).re / ((ψ a).re + ε)) by field_simp]
      exact mul_le_of_le_one_right ht0 ((div_le_one hpos).2 (by linarith))
    have h2 : ‖ψ b‖ ^ 2 * ((ψ a).re + ε)⁻¹ = ‖ψ b‖ ^ 2 / ((ψ a).re + ε) := by
      rw [div_eq_mul_inv]
    rw [h2]
    linarith
  set A : L →L[ℂ] L := (a : L →L[ℂ] L)
  set B : L →L[ℂ] L := (b : L →L[ℂ] L)
  set Cc : L →L[ℂ] L := (c : L →L[ℂ] L)
  set G : L →L[ℂ] L := (g : L →L[ℂ] L)
  have hAε : (aε : L →L[ℂ] L) = A + (ε : ℂ) • 1 := rfl
  have hS : (s : L →L[ℂ] L) = Cc + (ε : ℂ) • 1 - star B * G * B := rfl
  have hAGv : ∀ v, (aε : L →L[ℂ] L) (G v) = v := fun v => by
    have h := congrArg (fun T : starAlg N => (T : L →L[ℂ] L) v) hg1
    simpa using h
  have hGAv : ∀ v, G ((aε : L →L[ℂ] L) v) = v := fun v => by
    have h := congrArg (fun T : starAlg N => (T : L →L[ℂ] L) v) hg2
    simpa using h
  have hGs' : ∀ u w, ⟪G u, w⟫_ℂ = ⟪u, G w⟫_ℂ := fun u w => by
    have h : ContinuousLinearMap.adjoint G = G := by
      rw [← ContinuousLinearMap.star_eq_adjoint]
      exact congrArg Subtype.val hgs
    rw [← ContinuousLinearMap.adjoint_inner_left, h]
  have hBadj : ∀ u w, ⟪B u, w⟫_ℂ = ⟪u, star B w⟫_ℂ := fun u w => by
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
  have hsb : ((star b : starAlg N) : L →L[ℂ] L) = star B := rfl
  have iden : ⟪y0 + G (B y1), (aε : L →L[ℂ] L) (y0 + G (B y1))⟫_ℂ +
      ⟪y1, (s : L →L[ℂ] L) y1⟫_ℂ =
      (⟪y0, A y0⟫_ℂ + ⟪y0, B y1⟫_ℂ + ⟪y1, star B y0⟫_ℂ + ⟪y1, Cc y1⟫_ℂ) +
        (ε : ℂ) * (⟪y0, y0⟫_ℂ + ⟪y1, y1⟫_ℂ) := by
    rw [map_add, hAGv, inner_add_left, inner_add_right, inner_add_right,
      hGs' (B y1) ((aε : L →L[ℂ] L) y0), hGAv, hGs' (B y1) (B y1), hBadj y1 y0,
      hBadj y1 (G (B y1)), hS, hAε]
    have hm : (star B * G * B) y1 = star B (G (B y1)) := rfl
    simp only [add_apply, sub_apply, smul_apply, one_apply_eq_self, inner_add_right,
      inner_sub_right, inner_smul_right, hm]
    ring
  have i1 := re_inner_nonneg hc hn aε (by rw [IsSelfAdjoint, haε]) (fun ψ => by
    rw [hψaε, Complex.ofReal_re]; linarith [ha0 ψ]) (y0 + G (B y1))
  have i2 := re_inner_nonneg hc hn s hssa hspos y1
  have hre := congrArg Complex.re iden
  rw [Complex.add_re] at hre
  have hn' : ((ε : ℂ) * (⟪y0, y0⟫_ℂ + ⟪y1, y1⟫_ℂ)).re = ε * n := by
    simp only [inner_self_eq_norm_sq_to_K, n]
    simp [← Complex.ofReal_pow]
  rw [Complex.add_re, hn'] at hre
  nlinarith

end TridiscTetrablockParrott.Tridisc
