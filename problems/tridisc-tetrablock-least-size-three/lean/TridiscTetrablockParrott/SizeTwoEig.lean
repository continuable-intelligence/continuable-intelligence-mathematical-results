import TridiscTetrablockParrott.Statement
import TridiscTetrablockParrott.Tetra.YesCalculus

/-!
# Size at most two: a joint eigenvector of the adjoint tuple

Commuting endomorphisms of a nontrivial finite-dimensional complex vector space have a common
eigenvector. For a commuting tuple `T` on a nontrivial finite-dimensional Hilbert space this gives
`e ≠ 0` and a point `x₀` with `⟪e, p(T) y⟫ = p(x₀) ⟪e, y⟫` for every polynomial `p`.
-/

set_option autoImplicit false

open scoped ComplexConjugate InnerProductSpace

namespace TridiscTetrablockParrott.SizeTwo

/-- **A common eigenvector.** Commuting endomorphisms of a nontrivial finite-dimensional complex
vector space have a common eigenvector. -/
theorem exists_common_eigenvector {ι : Type*} :
    ∀ (n : ℕ) {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [Nontrivial V],
      Module.finrank ℂ V = n → ∀ (f : ι → Module.End ℂ V), (∀ i j, Commute (f i) (f j)) →
        ∃ v : V, v ≠ 0 ∧ ∃ μ : ι → ℂ, ∀ i, f i v = μ i • v := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro V _ _ _ _ hn f hf
  by_cases hsc : ∀ i, ∃ c : ℂ, f i = c • 1
  · obtain ⟨v, hv⟩ := exists_ne (0 : V)
    choose c hc using hsc
    exact ⟨v, hv, c, fun i => by rw [hc i]; rfl⟩
  push Not at hsc
  obtain ⟨i₀, hi₀⟩ := hsc
  obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue (f i₀)
  set W := Module.End.eigenspace (f i₀) μ with hW
  have hWbot : W ≠ ⊥ := hμ
  have hWtop : W ≠ ⊤ := by
    intro htop
    apply hi₀ μ
    ext x
    have hx : x ∈ W := by rw [htop]; trivial
    rw [Module.End.mem_eigenspace_iff] at hx
    simpa using hx
  have hmaps : ∀ j, ∀ x ∈ W, f j x ∈ W := by
    intro j x hx
    rw [Module.End.mem_eigenspace_iff] at hx ⊢
    have h := congrArg (fun g : Module.End ℂ V => g x) (hf i₀ j).eq
    simp only [Module.End.mul_apply] at h
    rw [h, hx, map_smul]
  let g : ι → Module.End ℂ W := fun j => (f j).restrict (hmaps j)
  have hg : ∀ i j, Commute (g i) (g j) := by
    intro i j
    ext x
    have h := congrArg (fun g : Module.End ℂ V => g x) (hf i j).eq
    simpa [g, LinearMap.restrict_apply] using h
  have hlt : Module.finrank ℂ W < n := hn ▸ Submodule.finrank_lt hWtop
  have : Nontrivial W := Submodule.nontrivial_iff_ne_bot.mpr hWbot
  obtain ⟨w, hw, ν, hν⟩ := ih _ hlt rfl g hg
  refine ⟨(w : V), fun h => hw (Subtype.ext h), ν, fun j => ?_⟩
  have := congrArg Subtype.val (hν j)
  simpa [g, LinearMap.restrict_apply] using this

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem clm_mul_apply (f g : E →L[ℂ] E) (x : E) : (f * g) x = f (g x) := rfl

/-- **The joint eigenvector of the adjoint tuple.** -/
theorem exists_joint_covector [FiniteDimensional ℂ E] [Nontrivial E] {d : ℕ}
    (T : Fin d → (E →L[ℂ] E))
    (hT : ∀ i j, Commute (T i) (T j)) :
    ∃ e : E, e ≠ 0 ∧ ∃ x₀ : Fin d → ℂ, ∀ i y, ⟪e, T i y⟫_ℂ = x₀ i * ⟪e, y⟫_ℂ := by
  have hc : ∀ i j, Commute (star (T i) : E →L[ℂ] E).toLinearMap (star (T j)).toLinearMap := by
    intro i j
    have h : star (T i) * star (T j) = star (T j) * star (T i) := by
      rw [← star_mul, ← star_mul, (hT j i).eq]
    exact congrArg ContinuousLinearMap.toLinearMap h
  obtain ⟨e, he, μ, hμ⟩ := exists_common_eigenvector _ rfl
    (fun i => (star (T i) : E →L[ℂ] E).toLinearMap) hc
  refine ⟨e, he, fun i => conj (μ i), fun i y => ?_⟩
  have h1 : ⟪e, T i y⟫_ℂ = ⟪star (T i) e, y⟫_ℂ := by
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
  have h2 : (star (T i) : E →L[ℂ] E) e = μ i • e := hμ i
  rw [h1, h2, inner_smul_left]

section Character

variable {d : ℕ} (T : Fin d → (E →L[ℂ] E)) (hT : ∀ i j, Commute (T i) (T j))
  {e : E} {x₀ : Fin d → ℂ} (he : ∀ i y, ⟪e, T i y⟫_ℂ = x₀ i * ⟪e, y⟫_ℂ)
include hT he

/-- The covector `e⋆` is a joint eigenvector of the polynomial calculus. -/
theorem inner_polyEval (p : MvPolynomial (Fin d) ℂ) (y : E) :
    ⟪e, polyEval T p y⟫_ℂ = MvPolynomial.eval x₀ p * ⟪e, y⟫_ℂ := by
  obtain ⟨φ, hφ⟩ := Tetra.exists_algHom_eq_polyEval T hT
  rw [← hφ]
  induction p using MvPolynomial.induction_on generalizing y with
  | C a =>
    rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, Algebra.algebraMap_eq_smul_one]
    simp
  | add p q hp hq =>
    rw [map_add, add_apply, inner_add_right, hp, hq, map_add, add_mul]
  | mul_X p i hp =>
    rw [map_mul, clm_mul_apply, hp, hφ, Tetra.polyEval_X, he, map_mul,
      MvPolynomial.eval_X]
    ring

/-- At the joint eigenvalue a unit `q(T)` gives `q(x₀) ≠ 0`, and `q(T)⁻¹` acts on `e⋆` by
`q(x₀)⁻¹`. -/
theorem eval_ne_zero_of_isUnit (he0 : e ≠ 0) {q : MvPolynomial (Fin d) ℂ}
    (hq : IsUnit (polyEval T q)) : MvPolynomial.eval x₀ q ≠ 0 := by
  intro h0
  obtain ⟨u, hu⟩ := hq
  have h1 := inner_polyEval T hT he q ((↑u⁻¹ : E →L[ℂ] E) e)
  rw [← hu, h0, zero_mul] at h1
  have h2 : (u : E →L[ℂ] E) ((↑u⁻¹ : E →L[ℂ] E) e) = e := by
    rw [← clm_mul_apply, Units.mul_inv]; rfl
  rw [h2] at h1
  exact he0 (inner_self_eq_zero.mp h1)

theorem inner_ringInverse {q : MvPolynomial (Fin d) ℂ} (hq : IsUnit (polyEval T q)) (y : E) :
    ⟪e, Ring.inverse (polyEval T q) y⟫_ℂ = (MvPolynomial.eval x₀ q)⁻¹ * ⟪e, y⟫_ℂ := by
  by_cases he0 : e = 0
  · simp [he0]
  have hne := eval_ne_zero_of_isUnit T hT he he0 hq
  have h1 := inner_polyEval T hT he q (Ring.inverse (polyEval T q) y)
  rw [← clm_mul_apply, Ring.mul_inverse_cancel _ hq] at h1
  change ⟪e, y⟫_ℂ = _ at h1
  rw [h1, ← mul_assoc, inv_mul_cancel₀ hne, one_mul]

/-- **The character.** `⟪e, p(T) q(T)⁻¹ y⟫ = (p(x₀)/q(x₀)) ⟪e, y⟫`. -/
theorem inner_ratEval {p q : MvPolynomial (Fin d) ℂ} (hq : IsUnit (polyEval T q)) (y : E) :
    ⟪e, (polyEval T p * Ring.inverse (polyEval T q)) y⟫_ℂ =
      MvPolynomial.eval x₀ p / MvPolynomial.eval x₀ q * ⟪e, y⟫_ℂ := by
  rw [clm_mul_apply, inner_polyEval T hT he, inner_ringInverse T hT he hq]
  ring

/-- **The scalar bound.** `|p(x₀)/q(x₀)| ≤ ‖p(T) q(T)⁻¹‖`. -/
theorem norm_eval_le (he0 : e ≠ 0) {p q : MvPolynomial (Fin d) ℂ}
    (hq : IsUnit (polyEval T q)) :
    ‖MvPolynomial.eval x₀ p / MvPolynomial.eval x₀ q‖ ≤
      ‖polyEval T p * Ring.inverse (polyEval T q)‖ := by
  set Y := polyEval T p * Ring.inverse (polyEval T q)
  have h1 := inner_ratEval T hT he (p := p) hq e
  rw [inner_self_eq_norm_sq_to_K] at h1
  have h2 : ‖⟪e, Y e⟫_ℂ‖ ≤ ‖Y‖ * ‖e‖ ^ 2 := by
    calc ‖⟪e, Y e⟫_ℂ‖ ≤ ‖e‖ * ‖Y e‖ := norm_inner_le_norm _ _
      _ ≤ ‖e‖ * (‖Y‖ * ‖e‖) := by gcongr; exact Y.le_opNorm e
      _ = ‖Y‖ * ‖e‖ ^ 2 := by ring
  rw [h1] at h2
  simp only [norm_mul, norm_pow, RCLike.norm_ofReal, abs_norm] at h2
  have hpos : 0 < ‖e‖ ^ 2 := by positivity
  exact le_of_mul_le_mul_right h2 hpos

end Character

end TridiscTetrablockParrott.SizeTwo
