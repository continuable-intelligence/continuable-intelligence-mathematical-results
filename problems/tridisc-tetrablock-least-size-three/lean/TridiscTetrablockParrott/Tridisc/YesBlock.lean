import TridiscTetrablockParrott.Tridisc.YesNormal

/-!
# `2 × 2` polynomial matrices at a commuting normal tuple

For a commuting normal tuple `N` with joint spectrum in `X` and a `2 × 2` matrix of polynomials
`P` with `‖P(z) v‖ ≤ C ‖v‖` for `z ∈ X`, the block operator `[P_ij(N)]` on `L ⊕ L` has norm at most
`C`: `C² - [P_ij(N)]* [P_ij(N)]` is a `2 × 2` matrix over `starAlg N` which is positive
semidefinite at every character, hence a positive operator (`re_inner_two_nonneg`).
-/

set_option autoImplicit false

open Set
open scoped ComplexConjugate InnerProductSpace

namespace TridiscTetrablockParrott.Tridisc

universe u

variable {d : ℕ} {L : Type u} [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]

/-- The scalar form: `C²(|x|² + 1) - |p₀₀x + p₀₁|² - |p₁₀x + p₁₁|²` as a Hermitian form. -/
theorem scalar_form (p00 p01 p10 p11 x : ℂ) (C : ℝ) :
    C ^ 2 * (‖x‖ ^ 2 + ‖(1 : ℂ)‖ ^ 2) - (‖p00 * x + p01 * 1‖ ^ 2 + ‖p10 * x + p11 * 1‖ ^ 2) =
      (C ^ 2 - ‖p00‖ ^ 2 - ‖p10‖ ^ 2) * ‖x‖ ^ 2 +
        2 * (conj x * -(conj p00 * p01 + conj p10 * p11)).re + (C ^ 2 - ‖p01‖ ^ 2 - ‖p11‖ ^ 2) := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.one_re, Complex.one_im, Complex.conj_re,
    Complex.conj_im, Complex.neg_re, Complex.neg_im]
  ring

theorem inner_map_map (X Y : L →L[ℂ] L) (u w : L) : ⟪X u, Y w⟫_ℂ = ⟪u, (star X * Y) w⟫_ℂ := by
  rw [ContinuousLinearMap.star_eq_adjoint]
  exact (ContinuousLinearMap.adjoint_inner_right X u (Y w)).symm

/-- **The block bound.** -/
theorem block_bound {X : Set (Fin d → ℂ)} {N : Fin d → (L →L[ℂ] L)} (hN : IsNormalTupleIn X N)
    (P : Fin 2 → Fin 2 → MvPolynomial (Fin d) ℂ) {C : ℝ}
    (hP : ∀ z ∈ X, ∀ v : Fin 2 → ℂ,
      ‖MvPolynomial.eval z (P 0 0) * v 0 + MvPolynomial.eval z (P 0 1) * v 1‖ ^ 2 +
        ‖MvPolynomial.eval z (P 1 0) * v 0 + MvPolynomial.eval z (P 1 1) * v 1‖ ^ 2 ≤
          C ^ 2 * (‖v 0‖ ^ 2 + ‖v 1‖ ^ 2))
    (y0 y1 : L) :
    ‖polyEval N (P 0 0) y0 + polyEval N (P 0 1) y1‖ ^ 2 +
        ‖polyEval N (P 1 0) y0 + polyEval N (P 1 1) y1‖ ^ 2 ≤ C ^ 2 * (‖y0‖ ^ 2 + ‖y1‖ ^ 2) := by
  obtain ⟨hc, hn, hs⟩ := hN
  let A : Fin 2 → Fin 2 → starAlg N := fun i j => polyEval (gen N) (P i j)
  have hA : ∀ i j, (A i j : L →L[ℂ] L) = polyEval N (P i j) := fun i j =>
    map_polyEval (starAlg N).toSubalgebra.val (gen N) (P i j)
  have hψA : ∀ (ψ : starAlg N →⋆ₐ[ℂ] ℂ) i j,
      ψ (A i j) = MvPolynomial.eval (fun k => ψ (gen N k)) (P i j) := fun ψ i j => by
    rw [← polyEval_point]; exact map_polyEval ψ.toAlgHom (gen N) (P i j)
  have hmem : ∀ ψ : starAlg N →⋆ₐ[ℂ] ℂ, (fun k => ψ (gen N k)) ∈ X := fun ψ =>
    hs (mem_jointSpectrum_of_character ψ)
  set c2 : ℂ := ((C ^ 2 : ℝ) : ℂ)
  let a : starAlg N := c2 • 1 - (star (A 0 0) * A 0 0 + star (A 1 0) * A 1 0)
  let b : starAlg N := -(star (A 0 0) * A 0 1 + star (A 1 0) * A 1 1)
  let c : starAlg N := c2 • 1 - (star (A 0 1) * A 0 1 + star (A 1 1) * A 1 1)
  have hc2 : star c2 = c2 := Complex.conj_ofReal _
  have ha : IsSelfAdjoint a := by
    simp only [IsSelfAdjoint, a, star_sub, star_add, star_smul, star_one, star_mul, star_star, hc2]
  have hcc : IsSelfAdjoint c := by
    simp only [IsSelfAdjoint, c, star_sub, star_add, star_smul, star_one, star_mul, star_star, hc2]
  have hmc : ∀ (ψ : starAlg N →⋆ₐ[ℂ] ℂ) (u w : starAlg N),
      ψ (star u * w) = conj (ψ u) * ψ w := fun ψ u w => by rw [map_mul, map_star]; rfl
  have hn2 : ∀ z : ℂ, conj z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := fun z => by
    rw [Complex.conj_mul']; push_cast; ring
  have hψa : ∀ ψ : starAlg N →⋆ₐ[ℂ] ℂ, (ψ a).re =
      C ^ 2 - ‖ψ (A 0 0)‖ ^ 2 - ‖ψ (A 1 0)‖ ^ 2 := fun ψ => by
    simp only [a, map_sub, map_add, map_smul, map_one, smul_eq_mul, mul_one, hmc, hn2, c2]
    simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re]
    ring
  have hψc : ∀ ψ : starAlg N →⋆ₐ[ℂ] ℂ, (ψ c).re =
      C ^ 2 - ‖ψ (A 0 1)‖ ^ 2 - ‖ψ (A 1 1)‖ ^ 2 := fun ψ => by
    simp only [c, map_sub, map_add, map_smul, map_one, smul_eq_mul, mul_one, hmc, hn2, c2]
    simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re]
    ring
  have hψb : ∀ ψ : starAlg N →⋆ₐ[ℂ] ℂ, ψ b =
      -(conj (ψ (A 0 0)) * ψ (A 0 1) + conj (ψ (A 1 0)) * ψ (A 1 1)) := fun ψ => by
    simp only [b, map_neg, map_add, hmc]
  have ha0 : ∀ ψ : starAlg N →⋆ₐ[ℂ] ℂ, 0 ≤ (ψ a).re := fun ψ => by
    have h := hP _ (hmem ψ) ![1, 0]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_zero, add_zero,
      norm_one, norm_zero, one_pow, zero_pow two_ne_zero, ← hψA] at h
    rw [hψa]; linarith
  have hq : ∀ (ψ : starAlg N →⋆ₐ[ℂ] ℂ) (x : ℂ),
      0 ≤ (ψ a).re * ‖x‖ ^ 2 + 2 * (conj x * ψ b).re + (ψ c).re := fun ψ x => by
    have h := hP _ (hmem ψ) ![x, 1]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, ← hψA] at h
    have e := scalar_form (ψ (A 0 0)) (ψ (A 0 1)) (ψ (A 1 0)) (ψ (A 1 1)) x C
    rw [hψa, hψc, hψb]
    simp only [mul_one, norm_one] at e h
    linarith
  have key := re_inner_two_nonneg hc hn a b c ha hcc ha0 hq y0 y1
  -- the operator identity
  have hcoeA : ((a : starAlg N) : L →L[ℂ] L) = c2 • 1 - (star (polyEval N (P 0 0)) *
      polyEval N (P 0 0) + star (polyEval N (P 1 0)) * polyEval N (P 1 0)) := by
    rw [← hA, ← hA]; rfl
  have hcoeB : ((b : starAlg N) : L →L[ℂ] L) = -(star (polyEval N (P 0 0)) *
      polyEval N (P 0 1) + star (polyEval N (P 1 0)) * polyEval N (P 1 1)) := by
    rw [← hA, ← hA, ← hA, ← hA]; rfl
  have hcoeC : ((c : starAlg N) : L →L[ℂ] L) = c2 • 1 - (star (polyEval N (P 0 1)) *
      polyEval N (P 0 1) + star (polyEval N (P 1 1)) * polyEval N (P 1 1)) := by
    rw [← hA, ← hA]; rfl
  rw [hcoeA, hcoeB, hcoeC] at key
  simp only [star_neg, star_add, star_mul, star_star] at key
  set T00 := polyEval N (P 0 0)
  set T01 := polyEval N (P 0 1)
  set T10 := polyEval N (P 1 0)
  set T11 := polyEval N (P 1 1)
  have hy : ∀ u : L, ‖u‖ ^ 2 = (⟪u, u⟫_ℂ).re := fun u => (inner_self_eq_norm_sq (𝕜 := ℂ) u).symm
  have hsq : ∀ u w : L, ‖u + w‖ ^ 2 =
      (⟪u, u⟫_ℂ).re + (⟪u, w⟫_ℂ).re + (⟪w, u⟫_ℂ).re + (⟪w, w⟫_ℂ).re := fun u w => by
    rw [hy (u + w), inner_add_left, inner_add_right, inner_add_right]
    simp only [Complex.add_re]
    ring
  rw [hsq, hsq, hy y0, hy y1, inner_map_map T00 T00, inner_map_map T00 T01, inner_map_map T01 T00,
    inner_map_map T01 T01, inner_map_map T10 T10, inner_map_map T10 T11, inner_map_map T11 T10,
    inner_map_map T11 T11]
  simp only [sub_apply, smul_apply, one_apply_eq_self, add_apply, neg_apply, inner_sub_right,
    inner_add_right, inner_neg_right, inner_smul_right, Complex.add_re, Complex.sub_re,
    Complex.neg_re, c2, Complex.re_ofReal_mul] at key
  linarith

end TridiscTetrablockParrott.Tridisc
