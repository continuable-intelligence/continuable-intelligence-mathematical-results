import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Algebra.CharP.Two
import Mathlib.Tactic.LinearCombination

set_option autoImplicit false

/-!
# Eight points of `AG(3, 2)` in a projective solid of characteristic 2

Points of `PG(3, F)` are rows of `F⁴`; four points are coplanar when the determinant of their
rows vanishes. Eight points `p_v` are labelled by `v ∈ F₂³`; the blocks of the Steiner quadruple
system `AG(3, 2)` are the fourteen affine planes of `F₂³`.

* `det_eq_zero_of_affineEight_parallel`: with `p000, p100, p010, p001` the unit rows,
  `p011 = (a0, 0, a2, a3)`, `p101 = (b0, b1, 0, b3)`, `p111 = (0, c1, c2, c3)` (the blocks
  `x1 = 0`, `x2 = 0`, `x1 + x2 + x3 = 1`) and `p110 = (e0, e1, e2, e3)`: if the blocks
  `x1 + x2 = 1`, `x1 + x3 = 0`, `x2 + x3 = 0`, `x2 + x3 = 1`, `x2 = 1` are coplanar, so are the
  two parallel blocks `x3 = 0` and `x3 = 1`.
* `det_eq_zero_of_affineEight_meeting`: with `p011, p111, p010, p001` the unit rows,
  `p000 = (a0, 0, a2, a3)`, `p110 = (b0, b1, b2, 0)`, `p101 = (c0, c1, 0, c3)`,
  `p100 = (0, d1, d2, d3)` (the blocks `x1 = 0`, `x2 = 1`, `x3 = 1`, `x1 + x2 + x3 = 1`):
  if the blocks `x1 + x2 = 0`, `x1 + x3 = 0`, `x2 + x3 = 0`, `x1 + x2 = 1`, `x1 + x3 = 1` are
  coplanar, so are the two meeting blocks `x3 = 0` and `x2 = 0`.

Four of the points in general position are the unit rows after a projectivity, and the nonzero
coordinates are those of eight points with no three collinear. So eight such points whose
coplanar quadruples contain all blocks of `AG(3, 2)` but two are coplanar on all fourteen
blocks. Each conclusion is a relation `X = Y` between two cubic monomials obtained from the
two-point minors, and the missing determinant is `X + Y = 2 X = 0`.
-/

namespace HadwigerAndPlane

section AffineEight

variable {F : Type*} [Field F]

/-- Two parallel blocks of `AG(3, 2)`: five coplanar blocks force the planes `x3 = 0` and
`x3 = 1` in characteristic 2. -/
theorem det_eq_zero_of_affineEight_parallel [CharP F 2]
    (a0 a2 a3 b0 b1 b3 c1 c2 c3 e0 e1 e2 e3 : F)
    (ha0 : a0 ≠ 0) (hb0 : b0 ≠ 0) (hb1 : b1 ≠ 0) (hc1 : c1 ≠ 0) (hc3 : c3 ≠ 0)
    (h8 : Matrix.det !![0, 1, 0, 0; 0, 0, 1, 0; b0, b1, 0, b3; a0, 0, a2, a3] = 0)
    (h9 : Matrix.det !![1, 0, 0, 0; 0, 0, 1, 0; b0, b1, 0, b3; 0, c1, c2, c3] = 0)
    (h11 : Matrix.det !![1, 0, 0, 0; 0, 1, 0, 0; a0, 0, a2, a3; 0, c1, c2, c3] = 0)
    (h12 : Matrix.det !![0, 0, 1, 0; 0, 0, 0, 1; e0, e1, e2, e3; b0, b1, 0, b3] = 0)
    (h4 : Matrix.det !![0, 0, 1, 0; e0, e1, e2, e3; a0, 0, a2, a3; 0, c1, c2, c3] = 0) :
    Matrix.det !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; e0, e1, e2, e3] = 0 ∧
      Matrix.det !![0, 0, 0, 1; b0, b1, 0, b3; a0, 0, a2, a3; 0, c1, c2, c3] = 0 := by
  have h2 : (2 : F) = 0 := CharTwo.two_eq_zero
  have e8 : Matrix.det !![0, 1, 0, 0; 0, 0, 1, 0; b0, b1, 0, b3; a0, 0, a2, a3] =
      -a0 * b3 + a3 * b0 := by
    simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
    ring
  have e9 : Matrix.det !![1, 0, 0, 0; 0, 0, 1, 0; b0, b1, 0, b3; 0, c1, c2, c3] =
      -b1 * c3 + b3 * c1 := by
    simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
    ring
  have e11 : Matrix.det !![1, 0, 0, 0; 0, 1, 0, 0; a0, 0, a2, a3; 0, c1, c2, c3] =
      a2 * c3 - a3 * c2 := by
    simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
    ring
  have e12 : Matrix.det !![0, 0, 1, 0; 0, 0, 0, 1; e0, e1, e2, e3; b0, b1, 0, b3] =
      -b0 * e1 + b1 * e0 := by
    simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
    ring
  have e4 : Matrix.det !![0, 0, 1, 0; e0, e1, e2, e3; a0, 0, a2, a3; 0, c1, c2, c3] =
      a0 * c1 * e3 - a0 * c3 * e1 - a3 * c1 * e0 := by
    simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
    ring
  have x1 : Matrix.det !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; e0, e1, e2, e3] = e3 := by
    simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
  have x3 : Matrix.det !![0, 0, 0, 1; b0, b1, 0, b3; a0, 0, a2, a3; 0, c1, c2, c3] =
      a0 * b1 * c2 + a2 * b0 * c1 := by
    simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
    ring
  rw [e8] at h8
  rw [e9] at h9
  rw [e11] at h11
  rw [e12] at h12
  rw [e4] at h4
  rw [x1, x3]
  have hp : b0 * b1 * (a3 * c1 * e0 - a0 * c3 * e1) = 0 := by
    linear_combination b1 * c1 * e0 * h8 + a0 * b0 * e1 * h9 + a0 * b3 * c1 * h12
  have hXY : a3 * c1 * e0 - a0 * c3 * e1 = 0 :=
    (mul_eq_zero.mp hp).resolve_left (mul_ne_zero hb0 hb1)
  have hq : a0 * c1 * e3 = 0 := by
    linear_combination h4 - hXY + a3 * c1 * e0 * h2
  have hr : c3 * (a2 * b0 * c1 - a0 * b1 * c2) = 0 := by
    linear_combination b0 * c1 * h11 + c1 * c2 * h8 + a0 * c2 * h9
  have hZ : a2 * b0 * c1 - a0 * b1 * c2 = 0 := (mul_eq_zero.mp hr).resolve_left hc3
  refine ⟨(mul_eq_zero.mp hq).resolve_left (mul_ne_zero ha0 hc1), ?_⟩
  linear_combination hZ + a0 * b1 * c2 * h2

/-- Two meeting blocks of `AG(3, 2)`: five coplanar blocks force the planes `x3 = 0` and
`x2 = 0` through `p000` and `p100` in characteristic 2. -/
theorem det_eq_zero_of_affineEight_meeting [CharP F 2]
    (a0 a2 a3 b0 b1 b2 c0 c1 c3 d1 d2 d3 : F) (ha2 : a2 ≠ 0) (ha3 : a3 ≠ 0)
    (h7 : Matrix.det !![a0, 0, a2, a3; b0, b1, b2, 0; 0, 0, 0, 1; 0, 1, 0, 0] = 0)
    (h9 : Matrix.det !![a0, 0, a2, a3; c0, c1, 0, c3; 0, 0, 1, 0; 0, 1, 0, 0] = 0)
    (h11 : Matrix.det !![a0, 0, a2, a3; 1, 0, 0, 0; 0, d1, d2, d3; 0, 1, 0, 0] = 0)
    (h8 : Matrix.det !![0, d1, d2, d3; 0, 0, 1, 0; c0, c1, 0, c3; 1, 0, 0, 0] = 0)
    (h10 : Matrix.det !![0, d1, d2, d3; 0, 0, 0, 1; b0, b1, b2, 0; 1, 0, 0, 0] = 0) :
    Matrix.det !![a0, 0, a2, a3; 0, d1, d2, d3; 0, 0, 1, 0; b0, b1, b2, 0] = 0 ∧
      Matrix.det !![a0, 0, a2, a3; 0, d1, d2, d3; 0, 0, 0, 1; c0, c1, 0, c3] = 0 := by
  have h2 : (2 : F) = 0 := CharTwo.two_eq_zero
  have e7 : Matrix.det !![a0, 0, a2, a3; b0, b1, b2, 0; 0, 0, 0, 1; 0, 1, 0, 0] =
      a0 * b2 - a2 * b0 := by
    simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
    ring
  have e9 : Matrix.det !![a0, 0, a2, a3; c0, c1, 0, c3; 0, 0, 1, 0; 0, 1, 0, 0] =
      -a0 * c3 + a3 * c0 := by
    simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
    ring
  have e11 : Matrix.det !![a0, 0, a2, a3; 1, 0, 0, 0; 0, d1, d2, d3; 0, 1, 0, 0] =
      -a2 * d3 + a3 * d2 := by
    simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
    ring
  have e8 : Matrix.det !![0, d1, d2, d3; 0, 0, 1, 0; c0, c1, 0, c3; 1, 0, 0, 0] =
      c1 * d3 - c3 * d1 := by
    simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
    ring
  have e10 : Matrix.det !![0, d1, d2, d3; 0, 0, 0, 1; b0, b1, b2, 0; 1, 0, 0, 0] =
      -b1 * d2 + b2 * d1 := by
    simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
    ring
  have y1 : Matrix.det !![a0, 0, a2, a3; 0, d1, d2, d3; 0, 0, 1, 0; b0, b1, b2, 0] =
      -a0 * b1 * d3 - a3 * b0 * d1 := by
    simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
    ring
  have y2 : Matrix.det !![a0, 0, a2, a3; 0, d1, d2, d3; 0, 0, 0, 1; c0, c1, 0, c3] =
      a0 * c1 * d2 + a2 * c0 * d1 := by
    simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
    ring
  rw [e7] at h7
  rw [e9] at h9
  rw [e11] at h11
  rw [e8] at h8
  rw [e10] at h10
  rw [y1, y2]
  have hp : a2 * (a0 * b1 * d3 - a3 * b0 * d1) = 0 := by
    linear_combination (-a0 * b1) * h11 + (-a0 * a3) * h10 + a3 * d1 * h7
  have hW : a0 * b1 * d3 - a3 * b0 * d1 = 0 := (mul_eq_zero.mp hp).resolve_left ha2
  have hq : a3 * (a0 * c1 * d2 - a2 * c0 * d1) = 0 := by
    linear_combination a0 * c1 * h11 + a0 * a2 * h8 + (-a2 * d1) * h9
  have hV : a0 * c1 * d2 - a2 * c0 * d1 = 0 := (mul_eq_zero.mp hq).resolve_left ha3
  constructor
  · linear_combination (-1 : F) * hW + (-a3 * b0 * d1) * h2
  · linear_combination hV + a2 * c0 * d1 * h2

end AffineEight

end HadwigerAndPlane
