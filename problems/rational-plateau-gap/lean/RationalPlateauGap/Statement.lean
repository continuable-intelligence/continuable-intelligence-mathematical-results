import Mathlib

/-!
# Statement: a rational gap at the plateau endpoints of the 1-ratio function

Morris and Sidorov (arXiv:1107.3506, Theorem 2.3(ii)) give the plateau `r⁻¹(p/q)` of the 1-ratio
function of the pair `{A₀, α A₁}` in closed form. With a standard pair `(u, v)` of slope `p/q`,
`B₁ = 𝒜(u)`, `B₂ = 𝒜(v)`, `A = B₁ B₂` and the Perron projection `P` of `A`, the left endpoint is

  `ρ(B₁ P)^q / ρ(A)^{q₁}`,  with `q = |u| + |v|`, `q₁ = |u|`.

This file states, on that formula and for all integer matrices `B₁, B₂ ≥ I` of determinant one
with `tr (B₁ B₂) > 2` and all `q₁ ≤ q`:

1. `GapStatement`: the Liouville gap between a rational `a/b` and the roots of an integer quadratic
   that does not vanish at `a/b`;
2. `HeightStatement`: the left endpoint is a root of an integer polynomial of degree exactly two
   whose coefficients are at most `2 H²`, `H = (8 σ⁴)^q`, `σ` the sum of the entries of `A`;
3. `ExclusionStatement`: a rational `a/b` at distance less than `1 / (3 b² H²)` from the left
   endpoint equals it.

`perronRoot A` is the larger root `(T + √(T² - 4)) / 2` of `X² - T X + 1`, `T = tr A`; for
`det A = 1` and `T > 2` it is the spectral radius `ρ(A)`. `perronProj A` is the spectral projection
`(A - ρ(A)⁻¹ I) / (ρ(A) - ρ(A)⁻¹)`; `Sanity.lean` proves that it is the limit of `ρ(A)⁻ⁿ Aⁿ`
used as the definition of `P` in the source, and that `B₁ P` has determinant zero, so that its
spectral radius is its trace, the quantity used here.
-/

set_option autoImplicit false

namespace RationalPlateauGap

/-- Integer `2 × 2` matrices. -/
abbrev Mat := Matrix (Fin 2) (Fin 2) ℤ

/-- The larger root `(T + √(T² - 4)) / 2` of `X² - T X + 1`, `T = tr A`: the spectral radius of
`A` when `det A = 1` and `tr A > 2`. -/
noncomputable def perronRoot (A : Mat) : ℝ :=
  ((A.trace : ℝ) + Real.sqrt ((A.trace : ℝ) ^ 2 - 4)) / 2

/-- The Perron projection `(A - ρ⁻¹ I) / (ρ - ρ⁻¹)`, `ρ = perronRoot A`. -/
noncomputable def perronProj (A : Mat) : Matrix (Fin 2) (Fin 2) ℝ :=
  (perronRoot A - (perronRoot A)⁻¹)⁻¹ • (A.map (Int.cast : ℤ → ℝ) - (perronRoot A)⁻¹ • 1)

/-- The left endpoint `ρ(B₁ P)^q / ρ(A)^{q₁}` of Morris-Sidorov, Theorem 2.3(ii), with
`A = B₁ B₂`; the rank-one matrix `B₁ P` has spectral radius equal to its trace. -/
noncomputable def leftEndpoint (B₁ B₂ : Mat) (q q₁ : ℕ) : ℝ :=
  ((B₁.map (Int.cast : ℤ → ℝ) * perronProj (B₁ * B₂)).trace) ^ q / perronRoot (B₁ * B₂) ^ q₁

/-- The sum of the entries of a matrix. -/
def entrySum (A : Mat) : ℤ := A 0 0 + A 0 1 + A 1 0 + A 1 1

/-- The height scale `(8 σ⁴)^q`, `σ` the sum of the entries of `A`. -/
def heightScale (A : Mat) (q : ℕ) : ℤ := (8 * entrySum A ^ 4) ^ q

/-- Liouville gap: a rational `a/b` and the two roots `e, e'` of an integer quadratic
`A x² + B x + C` that does not vanish at `a/b` satisfy `b² |A| |a/b - e| |a/b - e'| ≥ 1`. -/
def GapStatement : Prop :=
  ∀ (A B C a : ℤ) (b : ℕ), 0 < b → ∀ e e' : ℝ,
    (∀ x : ℝ, (A : ℝ) * x ^ 2 + B * x + C = A * (x - e) * (x - e')) →
    A * a ^ 2 + B * a * b + C * b ^ 2 ≠ 0 →
    1 ≤ (b : ℝ) ^ 2 * |(A : ℝ)| * |(a : ℝ) / b - e| * |(a : ℝ) / b - e'|

/-- Height of the left endpoint: for integer matrices `B₁, B₂ ≥ I` (entrywise) of determinant one
with `tr (B₁ B₂) > 2` and `q₁ ≤ q`, the left endpoint is a root of an integer polynomial
`c₂ X² + c₁ X + c₀` with `c₂ ≠ 0` and all coefficients at most `2 (8 σ⁴)^{2q}` in absolute value. -/
def HeightStatement : Prop :=
  ∀ B₁ B₂ : Mat, (∀ i j, (1 : Mat) i j ≤ B₁ i j) → (∀ i j, (1 : Mat) i j ≤ B₂ i j) →
    B₁.det = 1 → B₂.det = 1 → 2 < (B₁ * B₂).trace → ∀ q q₁ : ℕ, q₁ ≤ q →
    ∃ c₂ c₁ c₀ : ℤ, c₂ ≠ 0 ∧
      (c₂ : ℝ) * leftEndpoint B₁ B₂ q q₁ ^ 2 + c₁ * leftEndpoint B₁ B₂ q q₁ + c₀ = 0 ∧
      |c₂| ≤ 2 * heightScale (B₁ * B₂) q ^ 2 ∧ |c₁| ≤ 2 * heightScale (B₁ * B₂) q ^ 2 ∧
      |c₀| ≤ 2 * heightScale (B₁ * B₂) q ^ 2

/-- Exclusion: under the hypotheses of `HeightStatement`, a rational `a/b` with
`|a/b - e| < 1 / (3 b² (8 σ⁴)^{2q})`, `e` the left endpoint, equals `e`. -/
def ExclusionStatement : Prop :=
  ∀ B₁ B₂ : Mat, (∀ i j, (1 : Mat) i j ≤ B₁ i j) → (∀ i j, (1 : Mat) i j ≤ B₂ i j) →
    B₁.det = 1 → B₂.det = 1 → 2 < (B₁ * B₂).trace → ∀ q q₁ : ℕ, q₁ ≤ q →
    ∀ (a : ℤ) (b : ℕ), 0 < b →
      |(a : ℝ) / b - leftEndpoint B₁ B₂ q q₁| <
        1 / (3 * (b : ℝ) ^ 2 * (heightScale (B₁ * B₂) q : ℝ) ^ 2) →
      (a : ℝ) / b = leftEndpoint B₁ B₂ q q₁

/-- The three parts. -/
def Statement : Prop := GapStatement ∧ HeightStatement ∧ ExclusionStatement

end RationalPlateauGap
