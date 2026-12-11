import ConeFiltrations.Elimination

set_option autoImplicit false

/-!
# Quadrics through the Veronese variety and the extension criterion

`gram_eq_zero_iff`: a quadratic form vanishes on `W(univ) = V(P^n)` iff its Gram form is `0`.

`extends_iff`: for a symmetric `A`, a symmetric `Q` vanishing on `V(P^n)` with `A + Q` nonnegative
on the real points of `W(M₂)` exists iff `gram A ∈ C(M₂)`, that is (by `mem_cone_iff`) iff
`gram A = ∑ h_k ^ 2 + gram B` with `B` supported on `M₂` and nonnegative on the real points of
`W(M₂)`.
-/

namespace ConeFiltrations

open MvPolynomial

variable {σ : Type} [Fintype σ] [DecidableEq σ] {d : ℕ}

theorem complexQuad_value (Q : Matrix (Exponent σ d) (Exponent σ d) ℝ) (x : σ → ℂ) :
    complexQuad Q (fun α => value x α.1) = eval x (map Complex.ofRealHom (gram Q)) := by
  simp only [complexQuad, gram, map_sum, map_monomial, dotProduct, Matrix.mulVec,
    Matrix.map_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
  rw [eval_monomial_value, value_add, Complex.ofRealHom_eq_coe]
  ring

theorem mem_parametrized_univ {w : Exponent σ d → ℂ}
    (hw : w ∈ parametrized (Set.univ : Set (Exponent σ d))) :
    ∃ x : σ → ℂ, w = fun α => value x α.1 := by
  obtain ⟨x, hx⟩ := hw
  exact ⟨x, funext fun α => hx α (Set.mem_univ α)⟩

/-- A quadratic form vanishes on the Veronese variety iff its Gram form is the zero polynomial. -/
theorem gram_eq_zero_iff (Q : Matrix (Exponent σ d) (Exponent σ d) ℝ) :
    (∀ w ∈ parametrized (Set.univ : Set (Exponent σ d)), complexQuad Q w = 0) ↔ gram Q = 0 := by
  constructor
  · intro h
    have hmap : map Complex.ofRealHom (gram Q) = 0 := by
      refine MvPolynomial.funext fun x => ?_
      rw [← complexQuad_value, map_zero]
      exact h _ ⟨x, fun _ _ => rfl⟩
    exact map_injective _ Complex.ofRealHom.injective (by rw [hmap, map_zero])
  · intro h w hw
    obtain ⟨x, rfl⟩ := mem_parametrized_univ hw
    rw [complexQuad_value, h, map_zero, map_zero]

/-- The extension criterion: some quadric `Q` vanishing on `V(P^n)` makes `A + Q` nonnegative on
the real points of `W(M₂)` iff `gram A ∈ C(M₂)`. -/
theorem extends_iff_mem_cone {M₂ : Set (Exponent σ d)} {A : Matrix (Exponent σ d) (Exponent σ d) ℝ}
    (hA : A.IsSymm) :
    (∃ Q : Matrix (Exponent σ d) (Exponent σ d) ℝ, Q.IsSymm ∧
        (∀ w ∈ parametrized (Set.univ : Set (Exponent σ d)), complexQuad Q w = 0) ∧
          LocallyPSD M₂ (A + Q)) ↔ gram A ∈ cone M₂ := by
  constructor
  · rintro ⟨Q, hQ, hv, hpos⟩
    refine ⟨A + Q, hA.add hQ, ?_, hpos⟩
    rw [gram_add, (gram_eq_zero_iff Q).1 hv, add_zero]
  · rintro ⟨A₂, hA₂, hg, hpos⟩
    refine ⟨A₂ - A, hA₂.sub hA, (gram_eq_zero_iff _).2 (by rw [gram_sub, hg, sub_self]), ?_⟩
    rw [add_sub_cancel]
    exact hpos

/-- The existence question of Open Problem 5 of arXiv:2411.06468v1, restated for every number of
variables. -/
theorem extends_iff {M₂ : Set (Exponent σ d)} {A : Matrix (Exponent σ d) (Exponent σ d) ℝ}
    (hA : A.IsSymm) :
    (∃ Q : Matrix (Exponent σ d) (Exponent σ d) ℝ, Q.IsSymm ∧
        (∀ w ∈ parametrized (Set.univ : Set (Exponent σ d)), complexQuad Q w = 0) ∧
          LocallyPSD M₂ (A + Q)) ↔
      ∃ (s : ℕ) (h : Fin s → MvPolynomial σ ℝ) (B : Matrix (Exponent σ d) (Exponent σ d) ℝ),
        (∀ k, (h k).IsHomogeneous d) ∧ B.IsSymm ∧ SupportedOn M₂ B ∧ LocallyPSD M₂ B ∧
          gram A = ∑ k, h k ^ 2 + gram B :=
  (extends_iff_mem_cone hA).trans mem_cone_iff

end ConeFiltrations
