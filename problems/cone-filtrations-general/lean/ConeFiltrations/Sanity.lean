import ConeFiltrations.Main

set_option autoImplicit false

/-!
# Checks of the definitions

* `cone_nonneg`: the forms of a cone are nonnegative on `ℝ^σ`.
* `cone_isHomogeneous`: the cones consist of forms of degree `2 d`.
* `cone_empty`: without conditions on the coordinates the cone consists of the sums of squares.
* `realPoints_univ`: the values of the monomials at a real point are a real point of the
  Veronese variety.
* `statement_witness`: data satisfying the hypotheses of the four clauses of the statement.

The first, second and fourth check are adapted from the companion note on ternary forms (file
`Sanity.lean` there).
-/

namespace ConeFiltrations

open MvPolynomial

variable {σ : Type} [Fintype σ] [DecidableEq σ] {d : ℕ}

theorem cone_nonneg {M : Set (Exponent σ d)} {f : MvPolynomial σ ℝ} (hf : f ∈ cone M)
    (x : σ → ℝ) : 0 ≤ eval x f := by
  obtain ⟨A, -, rfl, hq⟩ := hf
  rw [eval_gram]
  exact hq _ (value_mem_realPoints M x)

theorem cone_isHomogeneous {M : Set (Exponent σ d)} {f : MvPolynomial σ ℝ} (hf : f ∈ cone M) :
    f.IsHomogeneous (2 * d) := by
  obtain ⟨A, -, rfl, -⟩ := hf
  refine IsHomogeneous.sum _ _ _ fun α _ => IsHomogeneous.sum _ _ _ fun β _ => ?_
  refine isHomogeneous_monomial _ ?_
  rw [map_add, degree_exponent, degree_exponent, two_mul]

theorem cone_empty : cone (∅ : Set (Exponent σ d)) = sumsOfSquares σ d := by
  ext f
  constructor
  · intro hf
    obtain ⟨s, h, B, hh, -, hS, -, rfl⟩ := mem_cone_iff.1 hf
    have hB : B = 0 := by
      ext α β
      by_contra hne
      exact (hS α β hne).1
    refine ⟨s, h, hh, ?_⟩
    rw [hB]
    simp [gram]
  · exact fun hf => sumsOfSquares_subset _ hf

theorem realPoints_univ (x : σ → ℝ) :
    (fun α : Exponent σ d => value x α.1) ∈ realPoints (Set.univ : Set (Exponent σ d)) :=
  value_mem_realPoints _ x

/-- The hypotheses of the four clauses of the statement are satisfiable. -/
theorem statement_witness : ∃ σ : Type, ∃ _ : Fintype σ, ∃ _ : DecidableEq σ, ∃ d : ℕ,
    (∃ M : Set (Exponent σ d), ∃ z : Exponent σ d → ℝ, ∃ _ : z ∈ realPoints M,
      ∃ ν : Exponent σ d, ∃ _ : ν ∉ M, ∃ _ : ℝ, True) ∧
    (∃ _ : Matrix (Exponent σ d) (Exponent σ d) ℝ, True) ∧
    (∃ _ : Set (Exponent σ d), ∃ _ : MvPolynomial σ ℝ, True) ∧
    ∃ _ : Set (Exponent σ d), ∃ A : Matrix (Exponent σ d) (Exponent σ d) ℝ, ∃ _ : A.IsSymm,
      True := by
  obtain ⟨ν, -⟩ := exists_exponent (σ := Fin 1) (d := 1) (γ := Finsupp.single 0 1) (by simp)
  exact ⟨Fin 1, inferInstance, inferInstance, 1,
    ⟨∅, _, value_mem_realPoints ∅ 0, ν, Set.notMem_empty ν, 0, trivial⟩, ⟨0, trivial⟩,
    ⟨∅, 0, trivial⟩, ∅, 0, Matrix.transpose_zero, trivial⟩

end ConeFiltrations
