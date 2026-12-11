import CirculantCopositiveSix.ArcPos
import CirculantCopositiveSix.ArcQuad

/-!
# The arc lemma: the certificate identity

With `yᵢ = xᵢ²`, `t = (1 + s) / 2` and `τ = T(t) y`, the form
`(∑ yᵢ)² · yᵀ T(t) y` equals `rhsA s y`, a sum of

* `yᵢ yᵢ₊₁ · q2(εᵢ, δᵢ)` (block `G`), `yᵢ yᵢ₊₂ · q3(εᵢ, δᵢ, yᵢ₊₄)` (block `H`),
  `yᵢ yᵢ₊₃ · q2(σᵢ, ρᵢ)` (block `K`);
* the square blocks `QI` in `(∑ τⱼ τⱼ₊₃, I')`, `QII` in `(F1₀, F1₁, F2₀, F2₁)` (using
  `F1₂ = -F1₀ - F1₁` and `F2₂ = -F2₀ - F2₁`) and `QR` in `(R'₀, R'₁, R'₂)`;
* squarefree quartic monomials with coefficients `cA`, `cB`.

The frames are written over any commutative `ℝ`-algebra, so that the same expression serves the
identity in `ℝ` (`master`, by `ring`) and the polynomial ring (`map_rhsA`). The index `i` of a
frame is the rotation of its arguments.
-/

set_option autoImplicit false

namespace CirculantCopositiveSix

open MvPolynomial Matrix

namespace ArcSOS

open YesK0 YesArc

section Frames

variable {A : Type*} [CommRing A] [Algebra ℝ A]

/-- Frame `ε₀ = (τ₀ - τ₁) / (1 + t)`. -/
noncomputable def epsF (s : ℝ) (y0 y1 y2 y3 y4 y5 : A) : A :=
  algebraMap ℝ A ((1 : ℝ)) * y0 +
    algebraMap ℝ A ((-1 : ℝ)) * y1 +
    algebraMap ℝ A ((1 : ℝ) * s) * y2 +
    algebraMap ℝ A ((-1 : ℝ) * s ^ 2 + (-1 : ℝ) * s + (1 : ℝ)) * y3 +
    algebraMap ℝ A ((1 : ℝ) * s ^ 2 + (1 : ℝ) * s + (-1 : ℝ)) * y4 +
    algebraMap ℝ A ((-1 : ℝ) * s) * y5

/-- Frame `δ₀ = (τ₀ + τ₁) / (1 - t)`. -/
noncomputable def dltF (s : ℝ) (y0 y1 y2 y3 y4 y5 : A) : A :=
  algebraMap ℝ A ((1 : ℝ)) * y0 +
    algebraMap ℝ A ((1 : ℝ)) * y1 +
    algebraMap ℝ A ((-1 : ℝ) * s + (-2 : ℝ)) * y2 +
    algebraMap ℝ A ((1 : ℝ) * s ^ 2 + (3 : ℝ) * s + (1 : ℝ)) * y3 +
    algebraMap ℝ A ((1 : ℝ) * s ^ 2 + (3 : ℝ) * s + (1 : ℝ)) * y4 +
    algebraMap ℝ A ((-1 : ℝ) * s + (-2 : ℝ)) * y5

/-- Frame `σ₀ = (τ₀ - τ₃) / ((2t - 1)(t + 1))`. -/
noncomputable def sigF (s : ℝ) (y0 y1 y2 y3 y4 y5 : A) : A :=
  algebraMap ℝ A ((1 : ℝ) * s) * y0 +
    algebraMap ℝ A ((-1 : ℝ)) * y1 +
    algebraMap ℝ A ((1 : ℝ)) * y2 +
    algebraMap ℝ A ((-1 : ℝ) * s) * y3 +
    algebraMap ℝ A ((1 : ℝ)) * y4 +
    algebraMap ℝ A ((-1 : ℝ)) * y5

/-- Frame `ρ₀ = (τ₀ + τ₃) / ((1 - t)(2t + 1))`. -/
noncomputable def rhoF (s : ℝ) (y0 y1 y2 y3 y4 y5 : A) : A :=
  algebraMap ℝ A ((1 : ℝ) * s + (2 : ℝ)) * y0 +
    algebraMap ℝ A ((-1 : ℝ)) * y1 +
    algebraMap ℝ A ((-1 : ℝ)) * y2 +
    algebraMap ℝ A ((1 : ℝ) * s + (2 : ℝ)) * y3 +
    algebraMap ℝ A ((-1 : ℝ)) * y4 +
    algebraMap ℝ A ((-1 : ℝ)) * y5

/-- Quadratic frame `∑ⱼ τⱼ τⱼ₊₃` (`j = 0, 1, 2`). -/
noncomputable def sBF (s : ℝ) (y0 y1 y2 y3 y4 y5 : A) : A :=
  algebraMap ℝ A ((-1 : ℝ) * s ^ 3 + (-3 : ℝ) * s ^ 2 + ((-1 : ℝ) / 2) * s + ((3 : ℝ) / 2)) * y0 *
      y0 +
    algebraMap ℝ A (((3 : ℝ) / 4) * s ^ 4 + (3 : ℝ) * s ^ 3 + ((13 : ℝ) / 4) * s ^ 2 + ((1 : ℝ) / 2)
        * s + ((-3 : ℝ) / 2)) * y0 * y1 +
    algebraMap ℝ A (((-1 : ℝ) / 2) * s ^ 5 + ((-5 : ℝ) / 2) * s ^ 4 + (-3 : ℝ) * s ^ 3 + (1 : ℝ) * s
        ^ 2 + ((1 : ℝ) / 2) * s + ((-3 : ℝ) / 2)) * y0 * y2 +
    algebraMap ℝ A (((1 : ℝ) / 4) * s ^ 6 + ((3 : ℝ) / 2) * s ^ 5 + ((11 : ℝ) / 4) * s ^ 4 + (1 : ℝ)
        * s ^ 3 + ((-3 : ℝ) / 2) * s ^ 2 + (-1 : ℝ) * s + (3 : ℝ)) * y0 * y3 +
    algebraMap ℝ A (((-1 : ℝ) / 2) * s ^ 5 + ((-5 : ℝ) / 2) * s ^ 4 + (-3 : ℝ) * s ^ 3 + (1 : ℝ) * s
        ^ 2 + ((1 : ℝ) / 2) * s + ((-3 : ℝ) / 2)) * y0 * y4 +
    algebraMap ℝ A (((3 : ℝ) / 4) * s ^ 4 + (3 : ℝ) * s ^ 3 + ((13 : ℝ) / 4) * s ^ 2 + ((1 : ℝ) / 2)
        * s + ((-3 : ℝ) / 2)) * y0 * y5 +
    algebraMap ℝ A ((-1 : ℝ) * s ^ 3 + (-3 : ℝ) * s ^ 2 + ((-1 : ℝ) / 2) * s + ((3 : ℝ) / 2)) * y1 *
        y1 +
    algebraMap ℝ A (((3 : ℝ) / 4) * s ^ 4 + (3 : ℝ) * s ^ 3 + ((13 : ℝ) / 4) * s ^ 2 + ((1 : ℝ) / 2)
        * s + ((-3 : ℝ) / 2)) * y1 * y2 +
    algebraMap ℝ A (((-1 : ℝ) / 2) * s ^ 5 + ((-5 : ℝ) / 2) * s ^ 4 + (-3 : ℝ) * s ^ 3 + (1 : ℝ) * s
        ^ 2 + ((1 : ℝ) / 2) * s + ((-3 : ℝ) / 2)) * y1 * y3 +
    algebraMap ℝ A (((1 : ℝ) / 4) * s ^ 6 + ((3 : ℝ) / 2) * s ^ 5 + ((11 : ℝ) / 4) * s ^ 4 + (1 : ℝ)
        * s ^ 3 + ((-3 : ℝ) / 2) * s ^ 2 + (-1 : ℝ) * s + (3 : ℝ)) * y1 * y4 +
    algebraMap ℝ A (((-1 : ℝ) / 2) * s ^ 5 + ((-5 : ℝ) / 2) * s ^ 4 + (-3 : ℝ) * s ^ 3 + (1 : ℝ) * s
        ^ 2 + ((1 : ℝ) / 2) * s + ((-3 : ℝ) / 2)) * y1 * y5 +
    algebraMap ℝ A ((-1 : ℝ) * s ^ 3 + (-3 : ℝ) * s ^ 2 + ((-1 : ℝ) / 2) * s + ((3 : ℝ) / 2)) * y2 *
        y2 +
    algebraMap ℝ A (((3 : ℝ) / 4) * s ^ 4 + (3 : ℝ) * s ^ 3 + ((13 : ℝ) / 4) * s ^ 2 + ((1 : ℝ) / 2)
        * s + ((-3 : ℝ) / 2)) * y2 * y3 +
    algebraMap ℝ A (((-1 : ℝ) / 2) * s ^ 5 + ((-5 : ℝ) / 2) * s ^ 4 + (-3 : ℝ) * s ^ 3 + (1 : ℝ) * s
        ^ 2 + ((1 : ℝ) / 2) * s + ((-3 : ℝ) / 2)) * y2 * y4 +
    algebraMap ℝ A (((1 : ℝ) / 4) * s ^ 6 + ((3 : ℝ) / 2) * s ^ 5 + ((11 : ℝ) / 4) * s ^ 4 + (1 : ℝ)
        * s ^ 3 + ((-3 : ℝ) / 2) * s ^ 2 + (-1 : ℝ) * s + (3 : ℝ)) * y2 * y5 +
    algebraMap ℝ A ((-1 : ℝ) * s ^ 3 + (-3 : ℝ) * s ^ 2 + ((-1 : ℝ) / 2) * s + ((3 : ℝ) / 2)) * y3 *
        y3 +
    algebraMap ℝ A (((3 : ℝ) / 4) * s ^ 4 + (3 : ℝ) * s ^ 3 + ((13 : ℝ) / 4) * s ^ 2 + ((1 : ℝ) / 2)
        * s + ((-3 : ℝ) / 2)) * y3 * y4 +
    algebraMap ℝ A (((-1 : ℝ) / 2) * s ^ 5 + ((-5 : ℝ) / 2) * s ^ 4 + (-3 : ℝ) * s ^ 3 + (1 : ℝ) * s
        ^ 2 + ((1 : ℝ) / 2) * s + ((-3 : ℝ) / 2)) * y3 * y5 +
    algebraMap ℝ A ((-1 : ℝ) * s ^ 3 + (-3 : ℝ) * s ^ 2 + ((-1 : ℝ) / 2) * s + ((3 : ℝ) / 2)) * y4 *
        y4 +
    algebraMap ℝ A (((3 : ℝ) / 4) * s ^ 4 + (3 : ℝ) * s ^ 3 + ((13 : ℝ) / 4) * s ^ 2 + ((1 : ℝ) / 2)
        * s + ((-3 : ℝ) / 2)) * y4 * y5 +
    algebraMap ℝ A ((-1 : ℝ) * s ^ 3 + (-3 : ℝ) * s ^ 2 + ((-1 : ℝ) / 2) * s + ((3 : ℝ) / 2)) * y5 *
        y5

/-- Quadratic frame `I'`, an exact quotient by `(1 - t)² (2t - 1)²`. -/
noncomputable def IpF (s : ℝ) (y0 y1 y2 y3 y4 y5 : A) : A :=
  algebraMap ℝ A ((32 : ℝ) * s ^ 2 + (112 : ℝ) * s + (76 : ℝ)) * y0 * y0 +
    algebraMap ℝ A ((-24 : ℝ) * s ^ 3 + (-108 : ℝ) * s ^ 2 + (-160 : ℝ) * s + (-100 : ℝ)) * y0 * y1
        +
    algebraMap ℝ A ((16 : ℝ) * s ^ 4 + (88 : ℝ) * s ^ 3 + (140 : ℝ) * s ^ 2 + (32 : ℝ) * s + (-28 :
        ℝ)) * y0 * y2 +
    algebraMap ℝ A ((-8 : ℝ) * s ^ 5 + (-52 : ℝ) * s ^ 4 + (-112 : ℝ) * s ^ 3 + (-68 : ℝ) * s ^ 2 +
        (80 : ℝ) * s + (152 : ℝ)) * y0 * y3 +
    algebraMap ℝ A ((16 : ℝ) * s ^ 4 + (88 : ℝ) * s ^ 3 + (140 : ℝ) * s ^ 2 + (32 : ℝ) * s + (-28 :
        ℝ)) * y0 * y4 +
    algebraMap ℝ A ((-24 : ℝ) * s ^ 3 + (-108 : ℝ) * s ^ 2 + (-160 : ℝ) * s + (-100 : ℝ)) * y0 * y5
        +
    algebraMap ℝ A ((32 : ℝ) * s ^ 2 + (112 : ℝ) * s + (76 : ℝ)) * y1 * y1 +
    algebraMap ℝ A ((-24 : ℝ) * s ^ 3 + (-108 : ℝ) * s ^ 2 + (-160 : ℝ) * s + (-100 : ℝ)) * y1 * y2
        +
    algebraMap ℝ A ((16 : ℝ) * s ^ 4 + (88 : ℝ) * s ^ 3 + (140 : ℝ) * s ^ 2 + (32 : ℝ) * s + (-28 :
        ℝ)) * y1 * y3 +
    algebraMap ℝ A ((-8 : ℝ) * s ^ 5 + (-52 : ℝ) * s ^ 4 + (-112 : ℝ) * s ^ 3 + (-68 : ℝ) * s ^ 2 +
        (80 : ℝ) * s + (152 : ℝ)) * y1 * y4 +
    algebraMap ℝ A ((16 : ℝ) * s ^ 4 + (88 : ℝ) * s ^ 3 + (140 : ℝ) * s ^ 2 + (32 : ℝ) * s + (-28 :
        ℝ)) * y1 * y5 +
    algebraMap ℝ A ((32 : ℝ) * s ^ 2 + (112 : ℝ) * s + (76 : ℝ)) * y2 * y2 +
    algebraMap ℝ A ((-24 : ℝ) * s ^ 3 + (-108 : ℝ) * s ^ 2 + (-160 : ℝ) * s + (-100 : ℝ)) * y2 * y3
        +
    algebraMap ℝ A ((16 : ℝ) * s ^ 4 + (88 : ℝ) * s ^ 3 + (140 : ℝ) * s ^ 2 + (32 : ℝ) * s + (-28 :
        ℝ)) * y2 * y4 +
    algebraMap ℝ A ((-8 : ℝ) * s ^ 5 + (-52 : ℝ) * s ^ 4 + (-112 : ℝ) * s ^ 3 + (-68 : ℝ) * s ^ 2 +
        (80 : ℝ) * s + (152 : ℝ)) * y2 * y5 +
    algebraMap ℝ A ((32 : ℝ) * s ^ 2 + (112 : ℝ) * s + (76 : ℝ)) * y3 * y3 +
    algebraMap ℝ A ((-24 : ℝ) * s ^ 3 + (-108 : ℝ) * s ^ 2 + (-160 : ℝ) * s + (-100 : ℝ)) * y3 * y4
        +
    algebraMap ℝ A ((16 : ℝ) * s ^ 4 + (88 : ℝ) * s ^ 3 + (140 : ℝ) * s ^ 2 + (32 : ℝ) * s + (-28 :
        ℝ)) * y3 * y5 +
    algebraMap ℝ A ((32 : ℝ) * s ^ 2 + (112 : ℝ) * s + (76 : ℝ)) * y4 * y4 +
    algebraMap ℝ A ((-24 : ℝ) * s ^ 3 + (-108 : ℝ) * s ^ 2 + (-160 : ℝ) * s + (-100 : ℝ)) * y4 * y5
        +
    algebraMap ℝ A ((32 : ℝ) * s ^ 2 + (112 : ℝ) * s + (76 : ℝ)) * y5 * y5

/-- Quadratic frame `F1₀`, an exact quotient by `(2t - 1)(1 - t)`. -/
noncomputable def F1F (s : ℝ) (y0 y1 y2 y3 y4 y5 : A) : A :=
  algebraMap ℝ A ((1 : ℝ) * s + (3 : ℝ)) * y0 * y0 +
    algebraMap ℝ A (((-1 : ℝ) / 2) * s ^ 4 + ((-5 : ℝ) / 2) * s ^ 3 + ((-3 : ℝ) / 2) * s ^ 2 + ((11
        : ℝ) / 2) * s + (3 : ℝ)) * y0 * y2 +
    algebraMap ℝ A ((-1 : ℝ) * s ^ 4 + (-6 : ℝ) * s ^ 3 + (-9 : ℝ) * s ^ 2 + (2 : ℝ) * s + (6 : ℝ))
        * y0 * y3 +
    algebraMap ℝ A (((-1 : ℝ) / 2) * s ^ 3 + (-3 : ℝ) * s ^ 2 + ((-7 : ℝ) / 2) * s + (3 : ℝ)) * y0 *
        y5 +
    algebraMap ℝ A ((-1 : ℝ) * s + (-3 : ℝ)) * y1 * y1 +
    algebraMap ℝ A (((1 : ℝ) / 2) * s ^ 3 + (3 : ℝ) * s ^ 2 + ((7 : ℝ) / 2) * s + (-3 : ℝ)) * y1 *
        y2 +
    algebraMap ℝ A ((1 : ℝ) * s ^ 4 + (6 : ℝ) * s ^ 3 + (9 : ℝ) * s ^ 2 + (-2 : ℝ) * s + (-6 : ℝ)) *
        y1 * y4 +
    algebraMap ℝ A (((1 : ℝ) / 2) * s ^ 4 + ((5 : ℝ) / 2) * s ^ 3 + ((3 : ℝ) / 2) * s ^ 2 + ((-11 :
        ℝ) / 2) * s + (-3 : ℝ)) * y1 * y5 +
    algebraMap ℝ A (((-1 : ℝ) / 2) * s ^ 3 + (-3 : ℝ) * s ^ 2 + ((-7 : ℝ) / 2) * s + (3 : ℝ)) * y2 *
        y3 +
    algebraMap ℝ A (((1 : ℝ) / 2) * s ^ 4 + ((5 : ℝ) / 2) * s ^ 3 + ((3 : ℝ) / 2) * s ^ 2 + ((-11 :
        ℝ) / 2) * s + (-3 : ℝ)) * y2 * y4 +
    algebraMap ℝ A ((1 : ℝ) * s + (3 : ℝ)) * y3 * y3 +
    algebraMap ℝ A (((-1 : ℝ) / 2) * s ^ 4 + ((-5 : ℝ) / 2) * s ^ 3 + ((-3 : ℝ) / 2) * s ^ 2 + ((11
        : ℝ) / 2) * s + (3 : ℝ)) * y3 * y5 +
    algebraMap ℝ A ((-1 : ℝ) * s + (-3 : ℝ)) * y4 * y4 +
    algebraMap ℝ A (((1 : ℝ) / 2) * s ^ 3 + (3 : ℝ) * s ^ 2 + ((7 : ℝ) / 2) * s + (-3 : ℝ)) * y4 *
        y5

/-- Quadratic frame `F2₀`, an exact quotient by `(1 - t)²`. -/
noncomputable def F2F (s : ℝ) (y0 y1 y2 y3 y4 y5 : A) : A :=
  algebraMap ℝ A ((-1 : ℝ) * s + (-3 : ℝ)) * y0 * y0 +
    algebraMap ℝ A ((1 : ℝ) * s ^ 4 + (7 : ℝ) * s ^ 3 + (16 : ℝ) * s ^ 2 + (14 : ℝ) * s + (6 : ℝ)) *
        y0 * y2 +
    algebraMap ℝ A ((1 : ℝ) * s ^ 4 + (6 : ℝ) * s ^ 3 + (9 : ℝ) * s ^ 2 + (-2 : ℝ) * s + (-6 : ℝ)) *
        y0 * y3 +
    algebraMap ℝ A ((1 : ℝ) * s ^ 3 + (7 : ℝ) * s ^ 2 + (14 : ℝ) * s + (6 : ℝ)) * y0 * y5 +
    algebraMap ℝ A ((1 : ℝ) * s + (3 : ℝ)) * y1 * y1 +
    algebraMap ℝ A ((-1 : ℝ) * s ^ 3 + (-7 : ℝ) * s ^ 2 + (-14 : ℝ) * s + (-6 : ℝ)) * y1 * y2 +
    algebraMap ℝ A ((-1 : ℝ) * s ^ 4 + (-6 : ℝ) * s ^ 3 + (-9 : ℝ) * s ^ 2 + (2 : ℝ) * s + (6 : ℝ))
        * y1 * y4 +
    algebraMap ℝ A ((-1 : ℝ) * s ^ 4 + (-7 : ℝ) * s ^ 3 + (-16 : ℝ) * s ^ 2 + (-14 : ℝ) * s + (-6 :
        ℝ)) * y1 * y5 +
    algebraMap ℝ A ((1 : ℝ) * s ^ 3 + (7 : ℝ) * s ^ 2 + (14 : ℝ) * s + (6 : ℝ)) * y2 * y3 +
    algebraMap ℝ A ((-1 : ℝ) * s ^ 4 + (-7 : ℝ) * s ^ 3 + (-16 : ℝ) * s ^ 2 + (-14 : ℝ) * s + (-6 :
        ℝ)) * y2 * y4 +
    algebraMap ℝ A ((-1 : ℝ) * s + (-3 : ℝ)) * y3 * y3 +
    algebraMap ℝ A ((1 : ℝ) * s ^ 4 + (7 : ℝ) * s ^ 3 + (16 : ℝ) * s ^ 2 + (14 : ℝ) * s + (6 : ℝ)) *
        y3 * y5 +
    algebraMap ℝ A ((1 : ℝ) * s + (3 : ℝ)) * y4 * y4 +
    algebraMap ℝ A ((-1 : ℝ) * s ^ 3 + (-7 : ℝ) * s ^ 2 + (-14 : ℝ) * s + (-6 : ℝ)) * y4 * y5

/-- Quadratic frame `R'₀`, an exact quotient by `(1 - t)(2t + 1)(2t - 1)(t + 1)`. -/
noncomputable def RpF (s : ℝ) (y0 y1 y2 y3 y4 y5 : A) : A :=
  algebraMap ℝ A ((1 : ℝ)) * y0 * y0 +
    algebraMap ℝ A ((-1 : ℝ) * s + (-1 : ℝ)) * y0 * y1 +
    algebraMap ℝ A ((1 : ℝ) * s ^ 2 + (2 : ℝ) * s + (-1 : ℝ)) * y0 * y2 +
    algebraMap ℝ A ((1 : ℝ)) * y1 * y1 +
    algebraMap ℝ A ((-1 : ℝ) * s + (-1 : ℝ)) * y1 * y2 +
    algebraMap ℝ A ((1 : ℝ)) * y2 * y2 +
    algebraMap ℝ A ((-1 : ℝ)) * y3 * y3 +
    algebraMap ℝ A ((1 : ℝ) * s + (1 : ℝ)) * y3 * y4 +
    algebraMap ℝ A ((-1 : ℝ) * s ^ 2 + (-2 : ℝ) * s + (1 : ℝ)) * y3 * y5 +
    algebraMap ℝ A ((-1 : ℝ)) * y4 * y4 +
    algebraMap ℝ A ((1 : ℝ) * s + (1 : ℝ)) * y4 * y5 +
    algebraMap ℝ A ((-1 : ℝ)) * y5 * y5

/-- Block `G`: pairs at cyclic distance 1. -/
noncomputable def blkG (s : ℝ) (y0 y1 y2 y3 y4 y5 : A) : A :=
  y0 * y1 * q2 (u_g1 s) (u_g2 s) (u_g3 s) (epsF s y0 y1 y2 y3 y4 y5) (dltF s y0 y1 y2 y3 y4 y5) +
    y1 * y2 * q2 (u_g1 s) (u_g2 s) (u_g3 s) (epsF s y1 y2 y3 y4 y5 y0) (dltF s y1 y2 y3 y4 y5 y0) +
    y2 * y3 * q2 (u_g1 s) (u_g2 s) (u_g3 s) (epsF s y2 y3 y4 y5 y0 y1) (dltF s y2 y3 y4 y5 y0 y1) +
    y3 * y4 * q2 (u_g1 s) (u_g2 s) (u_g3 s) (epsF s y3 y4 y5 y0 y1 y2) (dltF s y3 y4 y5 y0 y1 y2) +
    y4 * y5 * q2 (u_g1 s) (u_g2 s) (u_g3 s) (epsF s y4 y5 y0 y1 y2 y3) (dltF s y4 y5 y0 y1 y2 y3) +
    y5 * y0 * q2 (u_g1 s) (u_g2 s) (u_g3 s) (epsF s y5 y0 y1 y2 y3 y4) (dltF s y5 y0 y1 y2 y3 y4)

/-- Block `H`: pairs at cyclic distance 2. -/
noncomputable def blkH (s : ℝ) (y0 y1 y2 y3 y4 y5 : A) : A :=
  y0 * y2 * q3 (u_h1 s) (u_h2 s) (u_h3 s) (u_h4 s) (u_h5 s) (u_h6 s) (epsF s y0 y1 y2 y3 y4 y5)
      (dltF s y0 y1 y2 y3 y4 y5) y4 +
    y1 * y3 * q3 (u_h1 s) (u_h2 s) (u_h3 s) (u_h4 s) (u_h5 s) (u_h6 s) (epsF s y1 y2 y3 y4 y5 y0)
        (dltF s y1 y2 y3 y4 y5 y0) y5 +
    y2 * y4 * q3 (u_h1 s) (u_h2 s) (u_h3 s) (u_h4 s) (u_h5 s) (u_h6 s) (epsF s y2 y3 y4 y5 y0 y1)
        (dltF s y2 y3 y4 y5 y0 y1) y0 +
    y3 * y5 * q3 (u_h1 s) (u_h2 s) (u_h3 s) (u_h4 s) (u_h5 s) (u_h6 s) (epsF s y3 y4 y5 y0 y1 y2)
        (dltF s y3 y4 y5 y0 y1 y2) y1 +
    y4 * y0 * q3 (u_h1 s) (u_h2 s) (u_h3 s) (u_h4 s) (u_h5 s) (u_h6 s) (epsF s y4 y5 y0 y1 y2 y3)
        (dltF s y4 y5 y0 y1 y2 y3) y2 +
    y5 * y1 * q3 (u_h1 s) (u_h2 s) (u_h3 s) (u_h4 s) (u_h5 s) (u_h6 s) (epsF s y5 y0 y1 y2 y3 y4)
        (dltF s y5 y0 y1 y2 y3 y4) y3

/-- Block `K`: pairs at cyclic distance 3. -/
noncomputable def blkK (s : ℝ) (y0 y1 y2 y3 y4 y5 : A) : A :=
  y0 * y3 * q2 (u_k1 s) (u_k2 s) (u_k3 s) (sigF s y0 y1 y2 y3 y4 y5) (rhoF s y0 y1 y2 y3 y4 y5) +
    y1 * y4 * q2 (u_k1 s) (u_k2 s) (u_k3 s) (sigF s y1 y2 y3 y4 y5 y0) (rhoF s y1 y2 y3 y4 y5 y0) +
    y2 * y5 * q2 (u_k1 s) (u_k2 s) (u_k3 s) (sigF s y2 y3 y4 y5 y0 y1) (rhoF s y2 y3 y4 y5 y0 y1)

/-- The square blocks `QI`, `QII`, `QR`. -/
noncomputable def blkQ (s : ℝ) (y0 y1 y2 y3 y4 y5 : A) : A :=
  q2 (u_qi1 s) (u_qi2 s) (u_qi3 s) (sBF s y0 y1 y2 y3 y4 y5) (IpF s y0 y1 y2 y3 y4 y5) +
    q4 (2 * u_n11 s) (u_n11 s) (u_m0 s - u_m1 s / 2) ((u_m0 s + u_m1 s) / 2) (2 * u_n11 s) (u_m0 s /
        2 - u_m1 s) (u_m0 s - u_m1 s / 2) (2 * u_n22 s) (u_n22 s) (2 * u_n22 s) (F1F s y0 y1 y2 y3
        y4 y5) (F1F s y1 y2 y3 y4 y5 y0) (F2F s y0 y1 y2 y3 y4 y5) (F2F s y1 y2 y3 y4 y5 y0) +
    q3 (u_r0 s) (u_r1 s / 2) (-u_r1 s / 2) (u_r0 s) (u_r1 s / 2) (u_r0 s) (RpF s y0 y1 y2 y3 y4 y5)
        (RpF s y1 y2 y3 y4 y5 y0) (RpF s y2 y3 y4 y5 y0 y1)

/-- The squarefree quartic monomials. -/
noncomputable def blkC (s : ℝ) (y0 y1 y2 y3 y4 y5 : A) : A :=
  algebraMap ℝ A (u_cA s) * (y0 * y1 * y2 * y4 + y0 * y1 * y3 * y5 + y0 * y2 * y3 * y4 + y0 * y2 *
      y4 * y5 + y1 * y2 * y3 * y5 + y1 * y3 * y4 * y5) +
    algebraMap ℝ A (u_cB s) * (y0 * y1 * y3 * y4 + y0 * y2 * y3 * y5 + y1 * y2 * y4 * y5)

/-- The right side of the certificate. -/
noncomputable def rhsA (s : ℝ) (y0 y1 y2 y3 y4 y5 : A) : A :=
  blkG s y0 y1 y2 y3 y4 y5 + blkH s y0 y1 y2 y3 y4 y5 + blkK s y0 y1 y2 y3 y4 y5 + blkQ s y0 y1 y2
      y3 y4 y5 + blkC s y0 y1 y2 y3 y4 y5

variable {B : Type*} [CommRing B] [Algebra ℝ B]

theorem map_rhsA (f : A →ₐ[ℝ] B) (s : ℝ) (y0 y1 y2 y3 y4 y5 : A) :
    f (rhsA s y0 y1 y2 y3 y4 y5) = rhsA s (f y0) (f y1) (f y2) (f y3) (f y4) (f y5) := by
  simp only [rhsA, blkG, blkH, blkK, blkQ, blkC, epsF, dltF, sigF, rhoF, sBF, IpF, F1F, F2F, RpF,
      map_add, map_mul, AlgHom.commutes, map_q2, map_q3,
    map_q4]

end Frames

/-- `(∑ yᵢ)² · yᵀ T(t) y` with `t = (1 + s) / 2`. -/
noncomputable def fT (s y0 y1 y2 y3 y4 y5 : ℝ) : ℝ :=
  (y0 + y1 + y2 + y3 + y4 + y5) ^ 2 * ((-1 : ℝ) * s ^ 3 * y0 * y3 + (-1 : ℝ) * s ^ 3 * y1 * y4 + (-1
      : ℝ) * s ^ 3 * y2 * y5 + (1 : ℝ) * s ^ 2 * y0 * y2 + (-3 : ℝ) * s ^ 2 * y0 * y3 + (1 : ℝ) * s
      ^ 2 * y0 * y4 + (1 : ℝ) * s ^ 2 * y1 * y3 + (-3 : ℝ) * s ^ 2 * y1 * y4 + (1 : ℝ) * s ^ 2 * y1
      * y5 + (1 : ℝ) * s ^ 2 * y2 * y4 + (-3 : ℝ) * s ^ 2 * y2 * y5 + (1 : ℝ) * s ^ 2 * y3 * y5 +
      (-1 : ℝ) * s * y0 * y1 + (2 : ℝ) * s * y0 * y2 + (2 : ℝ) * s * y0 * y4 + (-1 : ℝ) * s * y0 *
      y5 + (-1 : ℝ) * s * y1 * y2 + (2 : ℝ) * s * y1 * y3 + (2 : ℝ) * s * y1 * y5 + (-1 : ℝ) * s *
      y2 * y3 + (2 : ℝ) * s * y2 * y4 + (-1 : ℝ) * s * y3 * y4 + (2 : ℝ) * s * y3 * y5 + (-1 : ℝ) *
      s * y4 * y5 + (1 : ℝ) * y0 ^ 2 + (-1 : ℝ) * y0 * y1 + (-1 : ℝ) * y0 * y2 + (2 : ℝ) * y0 * y3 +
      (-1 : ℝ) * y0 * y4 + (-1 : ℝ) * y0 * y5 + (1 : ℝ) * y1 ^ 2 + (-1 : ℝ) * y1 * y2 + (-1 : ℝ) *
      y1 * y3 + (2 : ℝ) * y1 * y4 + (-1 : ℝ) * y1 * y5 + (1 : ℝ) * y2 ^ 2 + (-1 : ℝ) * y2 * y3 + (-1
      : ℝ) * y2 * y4 + (2 : ℝ) * y2 * y5 + (1 : ℝ) * y3 ^ 2 + (-1 : ℝ) * y3 * y4 + (-1 : ℝ) * y3 *
      y5 + (1 : ℝ) * y4 ^ 2 + (-1 : ℝ) * y4 * y5 + (1 : ℝ) * y5 ^ 2)

set_option maxHeartbeats 20000000 in
-- one `ring` normalisation of a form of degree 6 in `y` with Gram entries of degree 8 in `s`
/-- **The certificate identity in `ℝ`.** -/
theorem master (s y0 y1 y2 y3 y4 y5 : ℝ) : fT s y0 y1 y2 y3 y4 y5 = rhsA s y0 y1 y2 y3 y4 y5 := by
  simp only [fT, rhsA, blkG, blkH, blkK, blkQ, blkC, epsF, dltF, sigF, rhoF, sBF, IpF, F1F, F2F,
      RpF, q2, q3, q4, Algebra.algebraMap_self_apply,
    u_g1, u_g2, u_g3, u_h1, u_h2, u_h3, u_h4, u_h5, u_h6, u_k1, u_k2, u_k3, u_qi1, u_qi2, u_qi3,
        u_n11, u_n22, u_m0, u_m1, u_r0, u_r1, u_cA, u_cB]
  ring

end ArcSOS

end CirculantCopositiveSix
