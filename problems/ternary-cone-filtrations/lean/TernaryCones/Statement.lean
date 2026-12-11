import Mathlib

set_option autoImplicit false

/-!
# Cones between the sums of squares and the nonnegative ternary forms

Let `x₀ > x₁ > x₂` and a monomial order be given. A set `M` of monomials of degree `d` defines the
variety `V(M)` of the projective space with one coordinate for each monomial of degree `d`: the
Zariski closure of the points whose coordinates in `M` are the values of these monomials at a point
of `ℂ³`, the other coordinates being free. The cone `C(M)` consists of the forms of degree `2 d`
that have a Gram matrix whose quadratic form is nonnegative on the real points of `V(M)`.

The statement decides, for the initial segments `M` of the order, which inclusions between
consecutive cones are strict.
-/

namespace TernaryCones

open scoped MonomialOrder

/-- The exponents of the ternary monomials of degree `d`. -/
abbrev Exponent (d : ℕ) : Type := ↥(Finset.finsuppAntidiag (Finset.univ : Finset (Fin 3)) d)

/-- The exponent of `x₀ ^ a * x₁ ^ b * x₂ ^ c`. -/
noncomputable def mon (a b c : ℕ) : Fin 3 →₀ ℕ :=
  Finsupp.single 0 a + Finsupp.single 1 b + Finsupp.single 2 c

/-- The value of a monomial at `x`. -/
def value {R : Type*} [CommSemiring R] (x : Fin 3 → R) (α : Fin 3 →₀ ℕ) : R := ∏ i, x i ^ α i

/-- The points whose coordinates in `M` are the values of the monomials in `M` at a point. -/
def parametrized {d : ℕ} (M : Set (Exponent d)) : Set (Exponent d → ℂ) :=
  {z | ∃ x : Fin 3 → ℂ, ∀ α ∈ M, z α = value x α.1}

/-- The real points of the Zariski closure of `parametrized M` (a cone): the real zeros of all
homogeneous complex polynomials that vanish on `parametrized M`. -/
def realPoints {d : ℕ} (M : Set (Exponent d)) : Set (Exponent d → ℝ) :=
  {z | ∀ (k : ℕ) (F : MvPolynomial (Exponent d) ℂ), F.IsHomogeneous k →
    (∀ w ∈ parametrized M, MvPolynomial.eval w F = 0) →
      MvPolynomial.eval (fun α => (z α : ℂ)) F = 0}

/-- The form with the Gram matrix `A`. -/
noncomputable def gram {d : ℕ} (A : Matrix (Exponent d) (Exponent d) ℝ) :
    MvPolynomial (Fin 3) ℝ :=
  ∑ α, ∑ β, MvPolynomial.monomial (α.1 + β.1) (A α β)

/-- The forms with a Gram matrix whose quadratic form is nonnegative on the real points of the
variety of `M`. -/
def cone {d : ℕ} (M : Set (Exponent d)) : Set (MvPolynomial (Fin 3) ℝ) :=
  {f | ∃ A : Matrix (Exponent d) (Exponent d) ℝ, A.IsSymm ∧ f = gram A ∧
    ∀ z ∈ realPoints M, 0 ≤ z ⬝ᵥ A.mulVec z}

/-- The sums of squares of forms of degree `d`. -/
def sumsOfSquares (d : ℕ) : Set (MvPolynomial (Fin 3) ℝ) :=
  {f | ∃ (s : ℕ) (h : Fin s → MvPolynomial (Fin 3) ℝ),
    (∀ k, (h k).IsHomogeneous d) ∧ f = ∑ k, h k ^ 2}

/-- The initial segment of the monomials that are at least `α`. -/
def above (m : MonomialOrder (Fin 3)) {d : ℕ} (α : Exponent d) : Set (Exponent d) :=
  {β | α.1 ≼[m] β.1}

/-- The initial segment of the monomials that are greater than `α`. -/
def strictlyAbove (m : MonomialOrder (Fin 3)) {d : ℕ} (α : Exponent d) : Set (Exponent d) :=
  {β | α.1 ≺[m] β.1}

/-- For every monomial order with `x₂ < x₁ < x₀` and every degree `d ≥ 3`: the cones of the initial
segments that end before `x₀ ^ (d - 2) * x₂ ^ 2` are the sums of squares, and every monomial after
it enlarges the cone strictly; the monomial itself does so if `x₀ * x₂ ^ 2 < x₁ ^ 3`. -/
def Statement : Prop :=
  ∀ m : MonomialOrder.{0, 0} (Fin 3), mon 0 0 1 ≺[m] mon 0 1 0 → mon 0 1 0 ≺[m] mon 1 0 0 →
    ∀ d, 3 ≤ d →
      (∀ α : Exponent d, mon (d - 2) 0 2 ≺[m] α.1 → cone (above m α) = sumsOfSquares d) ∧
      (∀ α : Exponent d, α.1 ≺[m] mon (d - 2) 0 2 →
        cone (strictlyAbove m α) ⊂ cone (above m α)) ∧
      ∀ α : Exponent d, α.1 = mon (d - 2) 0 2 → mon 1 0 2 ≺[m] mon 0 3 0 →
        cone (strictlyAbove m α) ⊂ cone (above m α)

/-- The monomials of degree `5`, the greatest first, for the order that compares first
`α₀ + α₁` and then `α₀`. -/
noncomputable def exampleMonomial : Fin 21 → Fin 3 →₀ ℕ :=
  ![mon 5 0 0, mon 4 1 0, mon 3 2 0, mon 2 3 0, mon 1 4 0, mon 0 5 0,
    mon 4 0 1, mon 3 1 1, mon 2 2 1, mon 1 3 1, mon 0 4 1,
    mon 3 0 2, mon 2 1 2, mon 1 2 2, mon 0 3 2,
    mon 2 0 3, mon 1 1 3, mon 0 2 3, mon 1 0 4, mon 0 1 4, mon 0 0 5]

/-- The first `j + 1` monomials of the example. -/
def exampleSet (j : ℕ) : Set (Exponent 5) :=
  {β | ∃ i : Fin 21, (i : ℕ) ≤ j ∧ β.1 = exampleMonomial i}

/-- The varieties of the example are indexed without repetition:
`0, 2, 3, 4, 5, 7, 8, …, 20` are the indices of the last monomial. -/
def exampleIndex (i : ℕ) : ℕ := if i = 0 then 0 else if i ≤ 4 then i + 1 else i + 2

/-- In the example the cones `0, …, 8` coincide with the sums of squares and the ten inclusions from
the cone `8` to the cone `18` are strict. -/
def ExampleStatement : Prop :=
  (∀ i ≤ 8, cone (exampleSet (exampleIndex i)) = sumsOfSquares 5) ∧
    ∀ i, 8 ≤ i → i < 18 →
      cone (exampleSet (exampleIndex i)) ⊂ cone (exampleSet (exampleIndex (i + 1)))

end TernaryCones
