import Mathlib

set_option autoImplicit false

/-!
# A Schur multiplier bound through the Haagerup tensor norm, in block form

For a complete family of orthogonal projections `P i` of a Hilbert space and coefficients
`M i j = ∑ k, d k * u i k * v j k` with `d k ≥ 0`,
`‖∑ i j, M i j • P i Z P j‖ ≤ α β ‖Z‖` whenever `∑ k, d k ‖u i k‖² ≤ α²` and
`∑ k, d k ‖v j k‖² ≤ β²` for all `i, j`. The proof is the Cauchy-Schwarz inequality. This is the
inequality `‖Φ‖_M ≤ ‖Φ‖_h` of Aleksandrov and Peller, Operator Lipschitz functions,
arXiv:1611.01593v1, Section 2.3, p. 41 ("It is easy to verify"), for finitely many projections.
-/

namespace BipyramidFuglede

open ComplexConjugate

section Hilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [CompleteSpace H] in
theorem inner_self_eq (z : H) : inner ℂ z z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [inner_self_eq_norm_sq_to_K]; norm_cast

/-- The squared norm of `∑ c i • P i x` for orthogonal projections. -/
theorem norm_sq_sum_smul (P : ι → H →L[ℂ] H)
    (hP : ∀ i j, P i * P j = if i = j then P i else 0) (hPs : ∀ i, star (P i) = P i)
    (c : ι → ℂ) (x : H) :
    ‖(∑ i, c i • P i) x‖ ^ 2 = ∑ i, ‖c i‖ ^ 2 * ‖P i x‖ ^ 2 := by
  have hin : ∀ i j, inner ℂ (P i x) (P j x) = if i = j then ((‖P i x‖ ^ 2 : ℝ) : ℂ) else 0 := by
    intro i j
    have e : inner ℂ (P i x) (P j x) = inner ℂ x ((P i * P j) x) := by
      rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint, hPs]
      rfl
    have e' : inner ℂ (P i x) (P i x) = inner ℂ x ((P i * P i) x) := by
      rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint, hPs]
      rfl
    rw [e, hP]
    by_cases hij : i = j
    · subst hij; rw [if_pos rfl, if_pos rfl, ← inner_self_eq, e', hP, if_pos rfl]
    · rw [if_neg hij, if_neg hij]; simp
  have h : ((‖(∑ i, c i • P i) x‖ ^ 2 : ℝ) : ℂ) = ((∑ i, ‖c i‖ ^ 2 * ‖P i x‖ ^ 2 : ℝ) : ℂ) := by
    rw [← inner_self_eq]
    simp only [_root_.sum_apply, _root_.smul_apply, sum_inner,
      inner_sum, inner_smul_left, inner_smul_right, hin, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    have e := Complex.mul_conj (c i)
    rw [Complex.normSq_eq_norm_sq] at e
    push_cast at e
    linear_combination (‖P i x‖ : ℂ) ^ 2 * e
  exact_mod_cast h

/-- **Block form** of the bound of a Schur multiplier by its Haagerup tensor norm. -/
theorem norm_block_sum_le {κ : Type*} [Fintype κ] (P : ι → H →L[ℂ] H)
    (hP : ∀ i j, P i * P j = if i = j then P i else 0) (hPs : ∀ i, star (P i) = P i)
    (hP₁ : ∑ i, P i = 1) (d : κ → ℝ) (hd : ∀ k, 0 ≤ d k) (u v : ι → κ → ℂ) {α β : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hu : ∀ i, ∑ k, d k * ‖u i k‖ ^ 2 ≤ α ^ 2)
    (hv : ∀ j, ∑ k, d k * ‖v j k‖ ^ 2 ≤ β ^ 2) (Z : H →L[ℂ] H) :
    ‖∑ i, ∑ j, (∑ k, (d k : ℂ) * u i k * v j k) • (P i * Z * P j)‖ ≤ α * β * ‖Z‖ := by
  set U : κ → H →L[ℂ] H := fun k => ∑ i, u i k • P i
  set V : κ → H →L[ℂ] H := fun k => ∑ j, v j k • P j
  set M := ∑ i, ∑ j, (∑ k, (d k : ℂ) * u i k * v j k) • (P i * Z * P j)
  have hM : M = ∑ k, (d k : ℂ) • (U k * Z * V k) := by
    simp only [M, U, V, Finset.sum_mul, Finset.mul_sum, Finset.sum_smul, Finset.smul_sum,
      smul_mul_assoc, mul_smul_comm, smul_smul]
    refine Finset.sum_comm.trans ?_
    refine (Finset.sum_congr rfl fun j _ => Finset.sum_comm).trans ?_
    refine Finset.sum_comm.trans ?_
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun i _ => ?_
    congr 1; ring
  have hUs : ∀ k, star (U k) = ∑ i, conj (u i k) • P i := by
    intro k
    simp only [U, star_sum, star_smul, hPs]
    rfl
  -- the sum of squares of the two sides
  have hsq : ∀ (w : ι → κ → ℂ) (γ : ℝ), (∀ i, ∑ k, d k * ‖w i k‖ ^ 2 ≤ γ ^ 2) → ∀ x : H,
      ∑ k, d k * ‖(∑ i, w i k • P i) x‖ ^ 2 ≤ γ ^ 2 * ‖x‖ ^ 2 := by
    intro w γ hw x
    have hx : ‖x‖ ^ 2 = ∑ i, ‖P i x‖ ^ 2 := by
      have := norm_sq_sum_smul P hP hPs (fun _ => 1) x
      simpa [← Finset.smul_sum, hP₁] using this
    simp only [norm_sq_sum_smul P hP hPs, Finset.mul_sum]
    rw [Finset.sum_comm, hx, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have := mul_le_mul_of_nonneg_right (hw i) (sq_nonneg ‖P i x‖)
    rw [Finset.sum_mul] at this
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun k _ => by ring)) this
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
  set y := M x
  have hU := hsq (fun i k => conj (u i k)) α (by simpa using hu) y
  have hV := hsq v β hv x
  -- the inner product
  have h₁ : ‖y‖ ^ 2 ≤ ‖Z‖ * ∑ k, d k * (‖star (U k) y‖ * ‖V k x‖) := by
    have e : ((‖y‖ ^ 2 : ℝ) : ℂ) = ∑ k, (d k : ℂ) * inner ℂ (star (U k) y) (Z (V k x)) := by
      rw [← inner_self_eq]
      conv_rhs => arg 2; ext k; rw [ContinuousLinearMap.star_eq_adjoint,
        ContinuousLinearMap.adjoint_inner_left]
      have : y = M x := rfl
      conv_lhs => arg 3; rw [this, hM]
      simp only [_root_.sum_apply, _root_.smul_apply, inner_sum,
        inner_smul_right]
      rfl
    have e₂ : ‖y‖ ^ 2 = ‖((‖y‖ ^ 2 : ℝ) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    rw [e₂, e, Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hd k)]
    have := (norm_inner_le_norm (𝕜 := ℂ) (star (U k) y) (Z (V k x))).trans
      (mul_le_mul_of_nonneg_left (Z.le_opNorm (V k x)) (norm_nonneg _))
    calc d k * ‖inner ℂ (star (U k) y) (Z (V k x))‖
        ≤ d k * (‖star (U k) y‖ * (‖Z‖ * ‖V k x‖)) := mul_le_mul_of_nonneg_left this (hd k)
      _ = ‖Z‖ * (d k * (‖star (U k) y‖ * ‖V k x‖)) := by ring
  -- Cauchy-Schwarz
  have h₂ : (∑ k, d k * (‖star (U k) y‖ * ‖V k x‖)) ^ 2 ≤
      (∑ k, d k * ‖star (U k) y‖ ^ 2) * ∑ k, d k * ‖V k x‖ ^ 2 :=
    Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun k _ => mul_nonneg (hd k) (sq_nonneg _))
      (fun k _ => mul_nonneg (hd k) (sq_nonneg _)) fun k _ => le_of_eq (by ring)
  have hU' : ∑ k, d k * ‖star (U k) y‖ ^ 2 ≤ α ^ 2 * ‖y‖ ^ 2 := by
    simpa only [hUs] using hU
  have hS0 : 0 ≤ ∑ k, d k * (‖star (U k) y‖ * ‖V k x‖) :=
    Finset.sum_nonneg fun k _ => mul_nonneg (hd k) (by positivity)
  have hZ := norm_nonneg Z
  have hy := norm_nonneg y
  have hx := norm_nonneg x
  set S := ∑ k, d k * (‖star (U k) y‖ * ‖V k x‖)
  have h₃ : S ^ 2 ≤ (α * ‖y‖) ^ 2 * (β * ‖x‖) ^ 2 := by
    refine h₂.trans ?_
    rw [mul_pow, mul_pow]
    exact mul_le_mul hU' hV (Finset.sum_nonneg fun k _ => mul_nonneg (hd k) (sq_nonneg _))
      (by positivity)
  have h₄ : S ≤ α * ‖y‖ * (β * ‖x‖) := by
    have : S ^ 2 ≤ (α * ‖y‖ * (β * ‖x‖)) ^ 2 := by rw [mul_pow]; exact h₃
    exact (pow_le_pow_iff_left₀ hS0 (by positivity) two_ne_zero).1 this
  have h₅ : ‖y‖ * ‖y‖ ≤ ‖y‖ * (α * β * ‖Z‖ * ‖x‖) := by nlinarith
  rcases hy.eq_or_lt with h0 | h0
  · rw [← h0]; positivity
  · exact le_of_mul_le_mul_left h₅ h0

end Hilbert

end BipyramidFuglede
