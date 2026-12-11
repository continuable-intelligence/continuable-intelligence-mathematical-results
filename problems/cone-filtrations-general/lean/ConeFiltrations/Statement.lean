import Mathlib

set_option autoImplicit false

/-!
# Cones between sums of squares and nonnegative forms in any number of variables

Let `σ` be a finite set of variables and `d` a degree. A set `M` of monomials of degree `d` defines
the variety `W(M)` of the projective space with one coordinate for each monomial of degree `d`: the
Zariski closure of the points whose coordinates in `M` are the values of these monomials at a point
of `ℂ^σ`, the other coordinates being free. For `M` the set of all monomials it is the Veronese
variety `V(P^n)`. The cone `C(M)` consists of the forms of degree `2 d` that have a Gram matrix
whose quadratic form is nonnegative on the real points of `W(M)`.

The statement collects four facts for every `σ` and `d`:

1. the real points of `W(M)` are invariant under translation of a coordinate outside `M`;
2. a quadratic form vanishes on the Veronese variety iff its Gram form is the zero polynomial;
3. `f ∈ C(M)` iff `f` is a sum of squares plus the Gram form of a matrix supported on `M` that is
   nonnegative on the real points of `W(M)`;
4. for a quadratic form `q` and a set `M₂`, a quadratic form `q'` vanishing on `V(P^n)` with
   `q + q' ≥ 0` on the real points of `W(M₂)` exists iff the Gram form of `q` decomposes as in 3
   for `M₂` (Open Problem 5 of arXiv:2411.06468v1 asks when such a `q'` exists).

The definitions of `Exponent`, `value`, `parametrized`, `realPoints`, `gram`, `cone` and
`sumsOfSquares` are those of the companion note on ternary forms with `Fin 3` replaced by `σ`.
-/

namespace ConeFiltrations

variable {σ : Type} [Fintype σ] [DecidableEq σ]

/-- The exponents of the monomials of degree `d` in the variables `σ`. -/
abbrev Exponent (σ : Type) [Fintype σ] [DecidableEq σ] (d : ℕ) : Type :=
  ↥(Finset.finsuppAntidiag (Finset.univ : Finset σ) d)

/-- The value of a monomial at `x`. -/
def value {R : Type*} [CommSemiring R] (x : σ → R) (α : σ →₀ ℕ) : R := ∏ i, x i ^ α i

/-- The points whose coordinates in `M` are the values of the monomials in `M` at a point. -/
def parametrized {d : ℕ} (M : Set (Exponent σ d)) : Set (Exponent σ d → ℂ) :=
  {z | ∃ x : σ → ℂ, ∀ α ∈ M, z α = value x α.1}

/-- The real points of the Zariski closure of `parametrized M` (a cone): the real zeros of all
homogeneous complex polynomials that vanish on `parametrized M`. -/
def realPoints {d : ℕ} (M : Set (Exponent σ d)) : Set (Exponent σ d → ℝ) :=
  {z | ∀ (k : ℕ) (F : MvPolynomial (Exponent σ d) ℂ), F.IsHomogeneous k →
    (∀ w ∈ parametrized M, MvPolynomial.eval w F = 0) →
      MvPolynomial.eval (fun α => (z α : ℂ)) F = 0}

/-- The form with the Gram matrix `A`. -/
noncomputable def gram {d : ℕ} (A : Matrix (Exponent σ d) (Exponent σ d) ℝ) :
    MvPolynomial σ ℝ :=
  ∑ α, ∑ β, MvPolynomial.monomial (α.1 + β.1) (A α β)

/-- The forms with a Gram matrix whose quadratic form is nonnegative on the real points of the
variety of `M`. -/
def cone {d : ℕ} (M : Set (Exponent σ d)) : Set (MvPolynomial σ ℝ) :=
  {f | ∃ A : Matrix (Exponent σ d) (Exponent σ d) ℝ, A.IsSymm ∧ f = gram A ∧
    ∀ z ∈ realPoints M, 0 ≤ z ⬝ᵥ A.mulVec z}

/-- The sums of squares of forms of degree `d`. -/
def sumsOfSquares (σ : Type) [Fintype σ] [DecidableEq σ] (d : ℕ) : Set (MvPolynomial σ ℝ) :=
  {f | ∃ (s : ℕ) (h : Fin s → MvPolynomial σ ℝ),
    (∀ k, (h k).IsHomogeneous d) ∧ f = ∑ k, h k ^ 2}

/-- The quadratic form of `A` at a real point. -/
def quad {d : ℕ} (A : Matrix (Exponent σ d) (Exponent σ d) ℝ) (z : Exponent σ d → ℝ) : ℝ :=
  z ⬝ᵥ A.mulVec z

/-- The quadratic form of the real matrix `Q` at a complex point. -/
noncomputable def complexQuad {d : ℕ} (Q : Matrix (Exponent σ d) (Exponent σ d) ℝ)
    (w : Exponent σ d → ℂ) : ℂ :=
  w ⬝ᵥ (Q.map (fun a : ℝ => (a : ℂ))).mulVec w

/-- The matrix `B` has its nonzero entries in the rows and columns of `M`. -/
def SupportedOn {d : ℕ} (M : Set (Exponent σ d)) (B : Matrix (Exponent σ d) (Exponent σ d) ℝ) :
    Prop :=
  ∀ α β, B α β ≠ 0 → α ∈ M ∧ β ∈ M

/-- The quadratic form of `B` is nonnegative on the real points of the variety of `M`. -/
def LocallyPSD {d : ℕ} (M : Set (Exponent σ d)) (B : Matrix (Exponent σ d) (Exponent σ d) ℝ) :
    Prop :=
  ∀ z ∈ realPoints M, 0 ≤ quad B z

/-- For every finite set of variables `σ` and every degree `d`:
1. real points of `W(M)` stay real points of `W(M)` under translation of a coordinate `ν ∉ M`;
2. a quadratic form vanishes on the Veronese variety `W(univ) = V(P^n)` iff its Gram form is `0`;
3. `f ∈ C(M)` iff `f = ∑ h_k ^ 2 + gram B` with forms `h_k` of degree `d` and a symmetric `B`
   supported on `M` and nonnegative on the real points of `W(M)`;
4. for a symmetric `A`: some symmetric `Q` vanishing on `V(P^n)` makes `A + Q` nonnegative on the
   real points of `W(M₂)` iff `gram A = ∑ h_k ^ 2 + gram B` as in 3 for `M₂`. -/
def Statement : Prop :=
  ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (d : ℕ),
    (∀ (M : Set (Exponent σ d)) (z : Exponent σ d → ℝ), z ∈ realPoints M →
      ∀ ν : Exponent σ d, ν ∉ M → ∀ t : ℝ, z + Pi.single ν t ∈ realPoints M) ∧
    (∀ Q : Matrix (Exponent σ d) (Exponent σ d) ℝ,
      (∀ w ∈ parametrized (Set.univ : Set (Exponent σ d)), complexQuad Q w = 0) ↔
        gram Q = 0) ∧
    (∀ (M : Set (Exponent σ d)) (f : MvPolynomial σ ℝ), f ∈ cone M ↔
      ∃ (s : ℕ) (h : Fin s → MvPolynomial σ ℝ) (B : Matrix (Exponent σ d) (Exponent σ d) ℝ),
        (∀ k, (h k).IsHomogeneous d) ∧ B.IsSymm ∧ SupportedOn M B ∧ LocallyPSD M B ∧
          f = ∑ k, h k ^ 2 + gram B) ∧
    ∀ (M₂ : Set (Exponent σ d)) (A : Matrix (Exponent σ d) (Exponent σ d) ℝ), A.IsSymm →
      ((∃ Q : Matrix (Exponent σ d) (Exponent σ d) ℝ, Q.IsSymm ∧
          (∀ w ∈ parametrized (Set.univ : Set (Exponent σ d)), complexQuad Q w = 0) ∧
            LocallyPSD M₂ (A + Q)) ↔
        ∃ (s : ℕ) (h : Fin s → MvPolynomial σ ℝ) (B : Matrix (Exponent σ d) (Exponent σ d) ℝ),
          (∀ k, (h k).IsHomogeneous d) ∧ B.IsSymm ∧ SupportedOn M₂ B ∧ LocallyPSD M₂ B ∧
            gram A = ∑ k, h k ^ 2 + gram B)

end ConeFiltrations
