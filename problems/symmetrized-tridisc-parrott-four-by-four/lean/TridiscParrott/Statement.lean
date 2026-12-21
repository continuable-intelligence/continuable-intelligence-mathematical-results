import Mathlib

/-!
# Rational dilation on the symmetrized tridisc: a Parrott triple of `4 × 4` matrices

S. Pal, *Rational dilation on the symmetrized tridisc: failure, success and unknown*,
arXiv:1610.00425v2 (quoted as `[P16]`), Section 1: "for a commuting tuple of operators
(T1, ..., Td) acting on a Hilbert space H for which a given compact subset K of C^d is a spectral
set whether or not we can find out a commuting normal tuple (N1, ..., Nd) acting on a bigger
Hilbert space K ⊇ H and having the distinguished boundary bK as a spectral set such that
f(T1, ..., Td) = P_H f(N1, ..., Nd)|_H, for all rational functions f in complex d-variables with
poles off K. [...] In this article, we show by a counter example that it fails in dimension three,
that is on the closed symmetrized tridisc". The example of `[P16]`, Section 7, acts on an
infinite-dimensional space, and the arXiv record of `[P16]` carries the author's comment
"Incomplete".

S. Pal, *Rational dilation for operators associated with spectral interpolation and distinguished
varieties*, arXiv:1712.05707v3, Example 5.11: "Whether every Γn-contraction consisting of commuting
matrices dilates to a Γn-unitary or not remains an open problem." (There a `Γn`-contraction is a
commuting tuple for which `Γn` is a spectral set, and a `Γn`-unitary dilation is a normal
`bΓn`-dilation.)

S. Mandal and S. K. Ray, arXiv:2609.37698v1 (quoted as `[MR]`), Theorem 0.1, settle the tetrablock
with a Parrott triple `T_j = [[0, A_j], [0, 0]]`, `A_j ∈ M_n`, `n` not given.

`Statement` is the question of `[P16]` at `K = Γ₃` with an explicit finite witness in the shape of
`[MR]`, Theorem 0.1, with `n = 2`: there are `A₁, A₂, A₃ ∈ M₂(ℂ)` such that the triple
`T_j = [[0, A_j], [0, 0]]` of operators on `ℂ² ⊕ ℂ²` commutes, has the closed symmetrized tridisc
`Γ₃ = {(z₁ + z₂ + z₃, z₁z₂ + z₂z₃ + z₃z₁, z₁z₂z₃) : |zᵢ| ≤ 1}` as a spectral set (rational
functions with poles off `Γ₃`), does not have `Γ₃` as a complete spectral set, has no normal
dilation with joint spectrum in the distinguished boundary `bΓ₃`, and has no dilation to the
restriction of a commuting normal triple with joint spectrum anywhere in `Γ₃`.

The operator layer (polynomial calculus, spectral sets, distinguished boundary, joint spectrum,
dilations; the section `Operators` below, whose docstrings cite `[MR]`) is copied verbatim from the
authors' formalization of the tetrablock (package `tetrablock-parrott-four-by-four` of the
collection), which copied it from the package `pentablock-rational-dilation`. Coordinates
`(s₁, s₂, s₃)` of `Γ₃` (written `(s₁, s₂, p)` in `[P16]`) are numbered `0, 1, 2`.
-/

set_option autoImplicit false

open scoped ComplexConjugate
open Set

namespace TridiscParrott

universe u v w

/-! ## Polynomials of a tuple of operators -/

section Tuple

variable {d : ℕ} {A : Type u} [Ring A] [Algebra ℂ A]

/-- The monomial `T₀ ^ α₀ * T₁ ^ α₁ * ⋯`, in this order. For commuting operators the order does not
matter; no commutativity is needed to write it down. -/
noncomputable def monomialAt (T : Fin d → A) (α : Fin d → ℕ) : A :=
  (List.ofFn fun i => T i ^ α i).prod

/-- The value `p(T)` of a polynomial `p ∈ ℂ[z₁, …, z_d]` at a tuple `T`. -/
noncomputable def polyEval (T : Fin d → A) (p : MvPolynomial (Fin d) ℂ) : A :=
  ∑ α ∈ p.support, p.coeff α • monomialAt T α

end Tuple

/-! ## Spectral sets and complete spectral sets -/

section Operators

variable {d : ℕ}
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- `X` is a spectral set for `T` in the sense of `[MR]`, Introduction (Arveson): for every rational
function `p / q` whose denominator has no zero on `X`, the operator `q(T)` is invertible and
`‖p(T) q(T)⁻¹‖ ≤ sup {|p(z) / q(z)| : z ∈ X}`. The supremum is written through its upper bounds
`C`. Invertibility of `q(T)` for all such `q` is the form in which "the joint spectrum of `T` lies
in `X`" enters the rational calculus. -/
def IsRationalSpectralSet (X : Set (Fin d → ℂ)) (T : Fin d → (H →L[ℂ] H)) : Prop :=
  ∀ (p q : MvPolynomial (Fin d) ℂ), (∀ z ∈ X, MvPolynomial.eval z q ≠ 0) →
    IsUnit (polyEval T q) ∧ ∀ C : ℝ,
      (∀ z ∈ X, ‖MvPolynomial.eval z p / MvPolynomial.eval z q‖ ≤ C) →
        ‖polyEval T p * Ring.inverse (polyEval T q)‖ ≤ C

/-- The operator on `Hᵏ`, the `ℓ²`-direct sum of `k` copies of `H`, with blocks `M i j`:
`(ξ_j)_j ↦ (∑_j M i j ξ_j)_i` (`[MR]` (1.2), the identification `M_k(B(H)) = B(Hᵏ)`). -/
noncomputable def blockOp {k : ℕ} (M : Fin k → Fin k → (H →L[ℂ] H)) :
    PiLp 2 (fun _ : Fin k => H) →L[ℂ] PiLp 2 (fun _ : Fin k => H) :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin k => H)).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.pi (fun i => ∑ j, M i j ∘L ContinuousLinearMap.proj j) ∘L
    (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin k => H)).toContinuousLinearMap

/-- `X` is a complete spectral set for `T` (`[MR]`, Introduction): for every `k` and every
`k × k` matrix `F = (p i j / q i j)` of rational functions whose denominators have no zero on `X`,
every `q i j (T)` is invertible and `‖F(T)‖_{B(Hᵏ)} ≤ sup {‖F(z)‖ : z ∈ X}`, where `F(T)` is the
block operator with blocks `p i j (T) q i j (T)⁻¹` and `‖F(z)‖` is the operator norm of the scalar
matrix `F(z)` on `ℓ²_k`. -/
def IsCompleteRationalSpectralSet (X : Set (Fin d → ℂ)) (T : Fin d → (H →L[ℂ] H)) : Prop :=
  ∀ (k : ℕ) (p q : Fin k → Fin k → MvPolynomial (Fin d) ℂ),
    (∀ i j, ∀ z ∈ X, MvPolynomial.eval z (q i j) ≠ 0) →
      (∀ i j, IsUnit (polyEval T (q i j))) ∧ ∀ C : ℝ,
        (∀ z ∈ X, ‖Matrix.toEuclideanCLM (n := Fin k) (𝕜 := ℂ)
            (Matrix.of fun i j => MvPolynomial.eval z (p i j) / MvPolynomial.eval z (q i j))‖ ≤ C) →
          ‖blockOp (fun i j => polyEval T (p i j) * Ring.inverse (polyEval T (q i j)))‖ ≤ C

/-! ## The distinguished boundary -/

/-- `B` is a closed boundary of `Ω`: a closed subset of the closure of `Ω` on which every function
analytic in `Ω` and continuous on the closure attains its maximum modulus. -/
def IsClosedBoundary (Ω B : Set (Fin d → ℂ)) : Prop :=
  IsClosed B ∧ B ⊆ closure Ω ∧
    ∀ f : (Fin d → ℂ) → ℂ, DiffContOnCl ℂ f Ω → ∃ z ∈ B, ∀ x ∈ closure Ω, ‖f x‖ ≤ ‖f z‖

/-- The distinguished boundary: the smallest closed subset of the closure of `Ω` on which every
function analytic in `Ω` and continuous on the closure attains its maximum modulus, written as the
intersection of all closed boundaries. -/
def distinguishedBoundary (Ω : Set (Fin d → ℂ)) : Set (Fin d → ℂ) :=
  ⋂₀ {B | IsClosedBoundary Ω B}

/-! ## Normal tuples and dilations -/

/-- The joint spectrum of a tuple relative to the algebra of all bounded operators:
`λ` with no `B₁, …, B_d` such that `∑ (N_i - λ_i) B_i = 1`. For a commuting normal tuple it is
contained in the joint spectrum used in `[MR]` (Waelbroeck), so requiring it to lie in a set is the
weaker requirement on a dilation. -/
def jointSpectrum (N : Fin d → (H →L[ℂ] H)) : Set (Fin d → ℂ) :=
  {l | ∀ B : Fin d → (H →L[ℂ] H), ∑ i, (N i - l i • 1) * B i ≠ 1}

/-- A commuting tuple of normal operators with joint spectrum in `X`. -/
def IsNormalTupleIn (X : Set (Fin d → ℂ)) (N : Fin d → (H →L[ℂ] H)) : Prop :=
  (∀ i j, Commute (N i) (N j)) ∧ (∀ i, IsStarNormal (N i)) ∧ jointSpectrum N ⊆ X

/-- `V` on `K` dilates `T` on `H` along the isometric embedding `j : H → K`:
`T₁^α₁ ⋯ T_d^α_d = j* V₁^α₁ ⋯ V_d^α_d j` for all `α`, equivalently `p(T) = j* p(V) j` for every
polynomial `p`. -/
def Dilates {K : Type v} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (j : H →ₗᵢ[ℂ] K) (T : Fin d → (H →L[ℂ] H)) (V : Fin d → (K →L[ℂ] K)) : Prop :=
  ∀ α : Fin d → ℕ, monomialAt T α =
    (ContinuousLinearMap.adjoint j.toContinuousLinearMap) ∘L monomialAt V α ∘L
      j.toContinuousLinearMap

/-- A normal `X`-dilation of `T` (`[MR]`, Introduction, with `X = ∂Ω`): a Hilbert space `K` in the
universe `v`, an isometry `j : H → K` and a commuting normal tuple `N` on `K` with joint spectrum in
`X` such that `p(T) = j* p(N) j` for every polynomial `p`. (`[MR]` asks this for every rational
function with poles off `Ω`; the polynomials are among them, so a dilation of `[MR]` is one
here.) -/
def HasNormalDilation (X : Set (Fin d → ℂ)) (T : Fin d → (H →L[ℂ] H)) : Prop :=
  ∃ (K : Type v) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
    (j : H →ₗᵢ[ℂ] K) (N : Fin d → (K →L[ℂ] K)), IsNormalTupleIn X N ∧ Dilates j T N

/-- `V` is the restriction to a joint invariant subspace of a commuting normal tuple with joint
spectrum in `X`; the larger space lies in the universe `w`. -/
def IsSubnormalIn (X : Set (Fin d → ℂ)) (V : Fin d → (H →L[ℂ] H)) : Prop :=
  ∃ (L : Type w) (_ : NormedAddCommGroup L) (_ : InnerProductSpace ℂ L) (_ : CompleteSpace L)
    (e : H →ₗᵢ[ℂ] L) (N : Fin d → (L →L[ℂ] L)),
    IsNormalTupleIn X N ∧ ∀ i x, N i (e x) = e (V i x)

/-- `T` has a dilation, on a Hilbert space in the universe `v`, to a tuple which is the restriction
of a commuting normal tuple with joint spectrum in `X` (an "isometric" dilation in the sense of
Bhattacharyya when `X` is the distinguished boundary). -/
def HasDilationIn (X : Set (Fin d → ℂ)) (T : Fin d → (H →L[ℂ] H)) : Prop :=
  ∃ (K : Type v) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
    (j : H →ₗᵢ[ℂ] K) (V : Fin d → (K →L[ℂ] K)), IsSubnormalIn.{v, w} X V ∧ Dilates j T V

end Operators

/-! ## The symmetrized tridisc -/

/-- The symmetrization map `π₃(z) = (z₁ + z₂ + z₃, z₁z₂ + z₂z₃ + z₃z₁, z₁z₂z₃)` (`[P16]`,
Abstract). -/
def symmetrize (z : Fin 3 → ℂ) : Fin 3 → ℂ :=
  ![z 0 + z 1 + z 2, z 0 * z 1 + z 1 * z 2 + z 2 * z 0, z 0 * z 1 * z 2]

/-- The open symmetrized tridisc `G₃ = π₃(𝔻³)`, the image of the open unit polydisc. -/
def symmetrizedTridisc : Set (Fin 3 → ℂ) :=
  symmetrize '' {z | ∀ i, ‖z i‖ < 1}

/-- The closed symmetrized tridisc `Γ₃ = π₃(𝔻̄³)`, the image of the closed unit polydisc
(`[P16]`, Abstract); it is the closure of `G₃`. -/
def closedSymmetrizedTridisc : Set (Fin 3 → ℂ) :=
  symmetrize '' {z | ∀ i, ‖z i‖ ≤ 1}

/-! ## The Parrott triple -/

/-- The Parrott triple of `[MR]`, Theorem 0.1, with `n = 2`: `T_j = [[0, A_j], [0, 0]]` acting on
`ℂ² ⊕ ℂ²` (the first summand is the first block row). -/
noncomputable def parrottTriple (A : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ) :
    Fin 3 → (EuclideanSpace ℂ (Fin 2 ⊕ Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2 ⊕ Fin 2)) :=
  fun j => Matrix.toEuclideanCLM (n := Fin 2 ⊕ Fin 2) (𝕜 := ℂ) (Matrix.fromBlocks 0 (A j) 0 0)

/-- **Rational dilation fails on the symmetrized tridisc with a Parrott triple of `4 × 4`
matrices.** There are `A₁, A₂, A₃ ∈ M₂(ℂ)` such that the triple `T_j = [[0, A_j], [0, 0]]` on
`ℂ² ⊕ ℂ²`
* is commuting,
* has the closed symmetrized tridisc `Γ₃` as a spectral set,
* does not have `Γ₃` as a complete spectral set,
* has no normal `bΓ₃`-dilation, `bΓ₃` the distinguished boundary of `G₃`, and
* has no dilation to the restriction of a commuting normal triple with joint spectrum anywhere in
  `Γ₃`.
The dilation space and the space of the normal extension range over two independent universes. -/
def Statement : Prop :=
  ∃ A : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ,
    (∀ i j, Commute (parrottTriple A i) (parrottTriple A j)) ∧
      IsRationalSpectralSet closedSymmetrizedTridisc (parrottTriple A) ∧
      ¬ IsCompleteRationalSpectralSet closedSymmetrizedTridisc (parrottTriple A) ∧
      ¬ HasNormalDilation.{0, v} (distinguishedBoundary symmetrizedTridisc) (parrottTriple A) ∧
      ¬ HasDilationIn.{0, v, w} closedSymmetrizedTridisc (parrottTriple A)

end TridiscParrott
