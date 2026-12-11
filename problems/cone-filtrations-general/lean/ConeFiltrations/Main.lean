import ConeFiltrations.Quadrics

set_option autoImplicit false

/-!
# The main theorem and the ternary instance

`main` assembles `realPoints_add_single`, `gram_eq_zero_iff`, `mem_cone_iff` and `extends_iff`.
With `σ = Fin 3` the definitions of this library are those of the companion note on ternary forms;
the ternary corollaries below restate its elimination theorem in its own words
(`ternary_exists_decomposition`), the two-sided form with `B` nonnegative on the real points of the
closure (`ternary_mem_cone_iff`), and the extension criterion.
-/

namespace ConeFiltrations

open MvPolynomial

theorem main : Statement := fun _ _ _ _ =>
  ⟨fun _ _ hz _ hν t => realPoints_add_single hz hν t, gram_eq_zero_iff,
    fun _ _ => mem_cone_iff, fun _ _ hA => extends_iff hA⟩

/-- Ternary forms: membership in the cone of a set of monomials, both directions. -/
theorem ternary_mem_cone_iff {d : ℕ} {M : Set (Exponent (Fin 3) d)} {f : MvPolynomial (Fin 3) ℝ} :
    f ∈ cone M ↔
      ∃ (s : ℕ) (h : Fin s → MvPolynomial (Fin 3) ℝ)
        (B : Matrix (Exponent (Fin 3) d) (Exponent (Fin 3) d) ℝ),
        (∀ k, (h k).IsHomogeneous d) ∧ B.IsSymm ∧ SupportedOn M B ∧ LocallyPSD M B ∧
          f = ∑ k, h k ^ 2 + gram B :=
  mem_cone_iff

/-- Ternary forms: the elimination theorem of the companion note on ternary forms
(`exists_decomposition` there),
in the same words. -/
theorem ternary_exists_decomposition {d : ℕ} {M : Set (Exponent (Fin 3) d)}
    {f : MvPolynomial (Fin 3) ℝ} (hf : f ∈ cone M) :
    ∃ (s : ℕ) (h : Fin s → MvPolynomial (Fin 3) ℝ)
      (A : Matrix (Exponent (Fin 3) d) (Exponent (Fin 3) d) ℝ),
      (∀ k, (h k).IsHomogeneous d) ∧ (∀ α β, A α β ≠ 0 → α ∈ M ∧ β ∈ M) ∧
        (∀ x, 0 ≤ eval x (gram A)) ∧ f = ∑ k, h k ^ 2 + gram A := by
  obtain ⟨s, h, B, hh, -, hS, hB, rfl⟩ := mem_cone_iff.1 hf
  refine ⟨s, h, B, hh, hS, fun x => ?_, rfl⟩
  rw [eval_gram]
  exact hB _ (value_mem_realPoints M x)

/-- Ternary forms: the extension criterion, the existence question of Open Problem 5
restated for `n = 2`. -/
theorem ternary_extends_iff {d : ℕ} {M₂ : Set (Exponent (Fin 3) d)}
    {A : Matrix (Exponent (Fin 3) d) (Exponent (Fin 3) d) ℝ} (hA : A.IsSymm) :
    (∃ Q : Matrix (Exponent (Fin 3) d) (Exponent (Fin 3) d) ℝ, Q.IsSymm ∧
        (∀ w ∈ parametrized (Set.univ : Set (Exponent (Fin 3) d)), complexQuad Q w = 0) ∧
          LocallyPSD M₂ (A + Q)) ↔
      ∃ (s : ℕ) (h : Fin s → MvPolynomial (Fin 3) ℝ)
        (B : Matrix (Exponent (Fin 3) d) (Exponent (Fin 3) d) ℝ),
        (∀ k, (h k).IsHomogeneous d) ∧ B.IsSymm ∧ SupportedOn M₂ B ∧ LocallyPSD M₂ B ∧
          gram A = ∑ k, h k ^ 2 + gram B :=
  extends_iff hA

end ConeFiltrations
