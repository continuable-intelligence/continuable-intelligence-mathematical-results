import CirculantCopositiveSix.YesK0

/-!
# The arc lemma: quadratic forms with real coefficients and their LDL squares

Quadratic forms in two, three and four elements `Zᵢ` of a commutative `ℝ`-algebra, with real
coefficients `mᵢⱼ` (the off-diagonal ones doubled):

* `q2 a b c E D = a E² + 2 b E D + c D²`;
* `q3` and `q4`: the same in three and four elements.

In the polynomial ring `MvPolynomial σ ℝ` each form is a sum of squares as soon as its leading
pivots are positive: completing the square on the first element leaves the form of the Schur
complement, scaled by the first pivot (`isSumSq_q2`, `isSumSq_q3`, `isSumSq_q4`). The maps
`map_q2`, `map_q3`, `map_q4` push an `ℝ`-algebra map through the forms.
-/

set_option autoImplicit false

namespace CirculantCopositiveSix

open MvPolynomial

namespace ArcSOS

open YesK0

section Forms

variable {A : Type*} [CommRing A] [Algebra ℝ A]

/-- The binary form `a E² + 2 b E D + c D²`. -/
def q2 (a b c : ℝ) (E D : A) : A :=
  algebraMap ℝ A a * E ^ 2 + 2 * algebraMap ℝ A b * E * D + algebraMap ℝ A c * D ^ 2

/-- The ternary form with diagonal `m₁₁, m₂₂, m₃₃` and off-diagonal entries `m₁₂, m₁₃, m₂₃`. -/
def q3 (m11 m12 m13 m22 m23 m33 : ℝ) (Z1 Z2 Z3 : A) : A :=
  algebraMap ℝ A m11 * Z1 ^ 2 + 2 * algebraMap ℝ A m12 * Z1 * Z2 +
    2 * algebraMap ℝ A m13 * Z1 * Z3 + algebraMap ℝ A m22 * Z2 ^ 2 +
    2 * algebraMap ℝ A m23 * Z2 * Z3 + algebraMap ℝ A m33 * Z3 ^ 2

/-- The quaternary form with entries `mᵢⱼ`, `i ≤ j`. -/
def q4 (m11 m12 m13 m14 m22 m23 m24 m33 m34 m44 : ℝ) (Z1 Z2 Z3 Z4 : A) : A :=
  algebraMap ℝ A m11 * Z1 ^ 2 + 2 * algebraMap ℝ A m12 * Z1 * Z2 +
    2 * algebraMap ℝ A m13 * Z1 * Z3 + 2 * algebraMap ℝ A m14 * Z1 * Z4 +
    algebraMap ℝ A m22 * Z2 ^ 2 + 2 * algebraMap ℝ A m23 * Z2 * Z3 +
    2 * algebraMap ℝ A m24 * Z2 * Z4 + algebraMap ℝ A m33 * Z3 ^ 2 +
    2 * algebraMap ℝ A m34 * Z3 * Z4 + algebraMap ℝ A m44 * Z4 ^ 2

variable {B : Type*} [CommRing B] [Algebra ℝ B]

theorem map_q2 (f : A →ₐ[ℝ] B) (a b c : ℝ) (E D : A) :
    f (q2 a b c E D) = q2 a b c (f E) (f D) := by
  simp only [q2, map_add, map_mul, map_pow, map_ofNat, AlgHom.commutes]

theorem map_q3 (f : A →ₐ[ℝ] B) (m11 m12 m13 m22 m23 m33 : ℝ) (Z1 Z2 Z3 : A) :
    f (q3 m11 m12 m13 m22 m23 m33 Z1 Z2 Z3) = q3 m11 m12 m13 m22 m23 m33 (f Z1) (f Z2) (f Z3) := by
  simp only [q3, map_add, map_mul, map_pow, map_ofNat, AlgHom.commutes]

theorem map_q4 (f : A →ₐ[ℝ] B) (m11 m12 m13 m14 m22 m23 m24 m33 m34 m44 : ℝ)
    (Z1 Z2 Z3 Z4 : A) :
    f (q4 m11 m12 m13 m14 m22 m23 m24 m33 m34 m44 Z1 Z2 Z3 Z4) =
      q4 m11 m12 m13 m14 m22 m23 m24 m33 m34 m44 (f Z1) (f Z2) (f Z3) (f Z4) := by
  simp only [q4, map_add, map_mul, map_pow, map_ofNat, AlgHom.commutes]

end Forms

section Squares

variable {σ : Type*}

theorem isSumSq_algebraMap {c : ℝ} (hc : 0 ≤ c) :
    IsSumSq (algebraMap ℝ (MvPolynomial σ ℝ) c) := by
  rw [algebraMap_eq]
  exact isSumSq_C hc

/-- A binary form with `a > 0` and `b² ≤ a c` is a sum of squares. -/
theorem isSumSq_q2 {a b c : ℝ} (ha : 0 < a) (hd : b ^ 2 ≤ a * c) (E D : MvPolynomial σ ℝ) :
    IsSumSq (q2 a b c E D) := by
  have key : q2 a b c E D =
      C a * (E + C (b / a) * D) ^ 2 + C ((a * c - b ^ 2) / a) * D ^ 2 := by
    apply MvPolynomial.funext
    intro x
    simp only [q2, algebraMap_eq, map_add, map_mul, map_pow, eval_C, map_ofNat]
    field_simp
    ring
  rw [key]
  exact (isSumSq_C_mul_sq ha.le _).add (isSumSq_C_mul_sq (div_nonneg (by linarith) ha.le) _)

/-- Completing the square on `Z₁`: the ternary form is a sum of squares when `m₁₁ > 0` and the
binary form of its Schur complement, scaled by `m₁₁`, is one. -/
theorem isSumSq_q3_of {m11 m12 m13 m22 m23 m33 : ℝ} (h1 : 0 < m11) {Z1 Z2 Z3 : MvPolynomial σ ℝ}
    (h : IsSumSq (q2 (m11 * m22 - m12 ^ 2) (m11 * m23 - m12 * m13) (m11 * m33 - m13 ^ 2) Z2 Z3)) :
    IsSumSq (q3 m11 m12 m13 m22 m23 m33 Z1 Z2 Z3) := by
  have key : q3 m11 m12 m13 m22 m23 m33 Z1 Z2 Z3 =
      C m11 * (Z1 + C (m12 / m11) * Z2 + C (m13 / m11) * Z3) ^ 2 +
        C (1 / m11) *
          q2 (m11 * m22 - m12 ^ 2) (m11 * m23 - m12 * m13) (m11 * m33 - m13 ^ 2) Z2 Z3 := by
    apply MvPolynomial.funext
    intro x
    simp only [q3, q2, algebraMap_eq, map_add, map_mul, map_pow, eval_C, map_ofNat]
    field_simp
    ring
  rw [key]
  exact (isSumSq_C_mul_sq h1.le _).add ((isSumSq_C (by positivity)).mul h)

/-- A ternary form with positive leading principal minors `m₁₁`, `m₁₁ m₂₂ - m₁₂²` and
nonnegative determinant (written through the Schur complement) is a sum of squares. -/
theorem isSumSq_q3 {m11 m12 m13 m22 m23 m33 : ℝ} (h1 : 0 < m11)
    (h2 : 0 < m11 * m22 - m12 ^ 2)
    (h3 : (m11 * m23 - m12 * m13) ^ 2 ≤ (m11 * m22 - m12 ^ 2) * (m11 * m33 - m13 ^ 2))
    (Z1 Z2 Z3 : MvPolynomial σ ℝ) : IsSumSq (q3 m11 m12 m13 m22 m23 m33 Z1 Z2 Z3) :=
  isSumSq_q3_of h1 (isSumSq_q2 h2 h3 _ _)

/-- Completing the square on `Z₁`: the quaternary form is a sum of squares when `m₁₁ > 0` and the
ternary form of its Schur complement, scaled by `m₁₁`, is one. -/
theorem isSumSq_q4 {m11 m12 m13 m14 m22 m23 m24 m33 m34 m44 : ℝ} (h1 : 0 < m11)
    {Z1 Z2 Z3 Z4 : MvPolynomial σ ℝ}
    (h : IsSumSq (q3 (m11 * m22 - m12 ^ 2) (m11 * m23 - m12 * m13) (m11 * m24 - m12 * m14)
      (m11 * m33 - m13 ^ 2) (m11 * m34 - m13 * m14) (m11 * m44 - m14 ^ 2) Z2 Z3 Z4)) :
    IsSumSq (q4 m11 m12 m13 m14 m22 m23 m24 m33 m34 m44 Z1 Z2 Z3 Z4) := by
  have key : q4 m11 m12 m13 m14 m22 m23 m24 m33 m34 m44 Z1 Z2 Z3 Z4 =
      C m11 * (Z1 + C (m12 / m11) * Z2 + C (m13 / m11) * Z3 + C (m14 / m11) * Z4) ^ 2 +
        C (1 / m11) *
          q3 (m11 * m22 - m12 ^ 2) (m11 * m23 - m12 * m13) (m11 * m24 - m12 * m14)
            (m11 * m33 - m13 ^ 2) (m11 * m34 - m13 * m14) (m11 * m44 - m14 ^ 2) Z2 Z3 Z4 := by
    apply MvPolynomial.funext
    intro x
    simp only [q4, q3, algebraMap_eq, map_add, map_mul, map_pow, eval_C, map_ofNat]
    field_simp
    ring
  rw [key]
  exact (isSumSq_C_mul_sq h1.le _).add ((isSumSq_C (by positivity)).mul h)

end Squares

end ArcSOS

end CirculantCopositiveSix
