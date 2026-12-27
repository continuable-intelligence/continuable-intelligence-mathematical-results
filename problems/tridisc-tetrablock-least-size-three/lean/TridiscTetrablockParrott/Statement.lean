import Mathlib

/-!
# Rational dilation on the symmetrized tridisc and on the tetrablock: explicit Parrott triples

Definitions of the project, and `Statement` about one explicit `4 × 4` triple.

* `IsFailureWitness X bX T`: the triple `T` commutes, has `X` as a spectral set and not as a
  complete spectral set, has no normal dilation with joint spectrum in `bX`, and has no dilation to
  the restriction of a commuting normal triple with joint spectrum in `X`.
* `tridiscMatrices` are the explicit matrices `A₁ = (5√6/6) E₁₁`, `A₂ = (5√3/12)(E₂₁ − E₁₂)`,
  `A₃ = (5√6/18) E₂₂`, and `parrottTriple A` is `T_j = [[0, A_j], [0, 0]]` on `ℂ² ⊕ ℂ²` (the
  shape of `[MR]`, Theorem 0.1).
* `tetrablockFailureSizes` is the set `S₀` of the `m` for which some commuting triple of `m × m`
  matrices has `Ē` as a spectral set and not as a complete spectral set.
* `Statement` asserts the five clauses of `IsFailureWitness` for the Parrott triple of
  `tridiscMatrices` on `Γ₃` and `bΓ₃`, that `3` lies in `S₀`, and that `4` is not its least
  element.

Sources. S. Pal, arXiv:1610.00425v2, Section 1 (rational dilation on `Γ₃`; quoted as `[P16]`);
S. Pal, arXiv:1712.05707v3, Example 5.11 ("Whether every Γn-contraction consisting of commuting
matrices dilates to a Γn-unitary or not remains an open problem."); S. Mandal and S. K. Ray,
arXiv:2609.37698v1, Theorem 0.1 (quoted as `[MR]`): "There exists n ∈ N and matrices
A1, A2, A3 ∈ Mn such that the commuting tuple (T1, T2, T3) where Tj = [[0, Aj], [0, 0]],
j = 1, 2, 3, has E as a spectral set but not as a complete spectral set. Consequently, rational
dilation fails on the tetrablock."

The operator layer is adapted from `tetrablock-parrott-four-by-four`, which copied it from
`pentablock-rational-dilation` of the collection.

Coordinates are numbered `0, 1, 2`.
-/

set_option autoImplicit false

open scoped ComplexConjugate
open Set

namespace TridiscTetrablockParrott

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

/-! ## Failure of rational dilation, clause by clause -/

section Failure

variable {d : ℕ}
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- `T` witnesses the failure of rational dilation on the compact set `X` with distinguished
boundary `B`: `T` commutes, `X` is a spectral set for `T` and not a complete spectral set,
`T` has no normal dilation with joint spectrum in `B`, and `T` has no dilation to the
restriction of a commuting normal tuple with joint spectrum in `X`. The dilation space lies in
the universe `v`, the space of the normal extension in the universe `w`. -/
def IsFailureWitness (X B : Set (Fin d → ℂ)) (T : Fin d → (H →L[ℂ] H)) : Prop :=
  (∀ i j, Commute (T i) (T j)) ∧ IsRationalSpectralSet X T ∧
    ¬ IsCompleteRationalSpectralSet X T ∧ ¬ HasNormalDilation.{u, v} B T ∧
    ¬ HasDilationIn.{u, v, w} X T

end Failure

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

/-- The explicit matrices of `Statement`: with `E_ij` the matrix units of `M₂(ℂ)`,
`A₁ = (5√6/6) E₁₁`, `A₂ = (5√3/12)(E₂₁ − E₁₂)`, `A₃ = (5√6/18) E₂₂`, that is
`A = (5/6) (√6 E₁₁, (√3/2)(E₂₁ − E₁₂), √(2/3) E₂₂)` (coordinates `s₁, s₂, s₃` of `Γ₃`
numbered `0, 1, 2`). -/
noncomputable def tridiscMatrices : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![!![5 * (Real.sqrt 6 : ℂ) / 6, 0; 0, 0],
    !![0, -(5 * (Real.sqrt 3 : ℂ) / 12); 5 * (Real.sqrt 3 : ℂ) / 12, 0],
    !![0, 0; 0, 5 * (Real.sqrt 6 : ℂ) / 18]]

/-! ## The tetrablock -/

/-- The tetrablock (`[MR]` (0.1); A. A. Abouhajar, M. C. White, N. J. Young, J. Geom. Anal. 17
(2007)): the points `x ∈ ℂ³` with `1 - x₁ z - x₂ w + x₃ z w ≠ 0` whenever `|z| ≤ 1` and `|w| ≤ 1`.
It is open; `[MR]` works with its closure `Ē` as the compact set `Ω`. -/
def tetrablock : Set (Fin 3 → ℂ) :=
  {x | ∀ z w : ℂ, ‖z‖ ≤ 1 → ‖w‖ ≤ 1 → 1 - x 0 * z - x 1 * w + x 2 * z * w ≠ 0}

/-! ## Matrix sizes of a failure on the tetrablock -/

/-- The operators on `ℂ^ι` (Euclidean norm) of a triple of complex `ι × ι` matrices. -/
noncomputable def matrixTriple {ι : Type} [Fintype ι] [DecidableEq ι] (M : Fin 3 → Matrix ι ι ℂ) :
    Fin 3 → (EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) :=
  fun j => Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (M j)

/-- The matrix sizes `m` at which rational dilation fails on the closed tetrablock `Ē`: there is a
commuting triple `M` of `m × m` complex matrices (indexed by a finite type of cardinality `m`,
acting on `ℂ^m` with its Euclidean norm) for which `Ē` is a spectral set and not a complete
spectral set. By Arveson's theorem, as recalled in `[MR]`, Introduction, a complete spectral set is
what rational dilation requires; the least element of this set is
`d₀(Ē)`. -/
def tetrablockFailureSizes : Set ℕ :=
  {m | ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι), Fintype.card ι = m ∧
    ∃ M : Fin 3 → Matrix ι ι ℂ,
      (∀ i j, Commute (matrixTriple M i) (matrixTriple M j)) ∧
        IsRationalSpectralSet (closure tetrablock) (matrixTriple M) ∧
        ¬ IsCompleteRationalSpectralSet (closure tetrablock) (matrixTriple M)}

/-! ## The statement -/

/-- **Rational dilation fails on `Γ₃` for an explicit triple of `4 × 4` matrices, and `4` is not
the least matrix size of a failure on `Ē`.**
* The triple `T_j = [[0, A_j], [0, 0]]` on `ℂ² ⊕ ℂ²` with the explicit `A = tridiscMatrices`
  commutes, has the closed symmetrized tridisc `Γ₃` as a spectral set and not as a complete
  spectral set, has no normal `bΓ₃`-dilation (`bΓ₃` the distinguished boundary of `G₃`), and has
  no dilation to the restriction of a commuting normal triple with joint spectrum in `Γ₃`.
* Some commuting triple of `3 × 3` matrices has the closed tetrablock `Ē` as a spectral set
  and not as a complete spectral set (`3 ∈ tetrablockFailureSizes`), so `4` is not the least
  matrix size of a failure of rational dilation on `Ē`.
In the first clause, dilation spaces and normal extension spaces range over two independent
universes. -/
def Statement : Prop :=
  IsFailureWitness.{0, v, w} closedSymmetrizedTridisc (distinguishedBoundary symmetrizedTridisc)
      (parrottTriple tridiscMatrices) ∧
    (3 ∈ tetrablockFailureSizes ∧ ¬ IsLeast tetrablockFailureSizes 4)

end TridiscTetrablockParrott
