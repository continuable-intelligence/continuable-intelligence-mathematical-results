import RotaBinary.PFrame
import RotaBinary.SharedPlane

/-!
# Case P-exchange: columns 2, 3 by the mixed Plücker pairing, and the transport to any frame

* `flatY_swap_sum`: in the flat frame of `pFrame_good` (row `0` the coordinate basis in order,
  `P = span (e 0, e 1)` inside the hyperplanes of columns `0, 1`), the block `Y` of columns
  `2, 3` summed over the four orderings of the remaining pair `b, b'` of row `1` and `w, w'` of
  row `2` is the mixed pairing
  `μ = m02 (b,b') m13 (w,w') + m13 (b,b') m02 (w,w') + m03 (b,b') m12 (w,w') +
  m12 (b,b') m03 (w,w')`
  of the Plücker vectors of `span (b, b')` and `span (w, w')` (an identity in characteristic
  `2`).
  So `μ ≠ 0` decides columns `2, 3` (`exists_flatY_ne`).
* `r2'_three_of_flat`: the conditions of `pFrame_good` read in the coordinates of any row
  (`flatCoord`: the inverse of the matrix of that row in the order `α`) give the conclusion of
  `R2' 3` at the frame; `r2'_three_of_flat_mu` replaces the block `Y` by `μ ≠ 0`.
-/

set_option autoImplicit false

namespace RotaBinary

open Matrix

/-- The block `Y` of the flat frame: column `2` holds `e 2, b2, w2`, column `3` holds
`e 3, b3, w3`. -/
def flatY (b2 w2 b3 w3 : Fin 4 → ZMod 2) : ZMod 2 :=
  minor2 1 3 b2 w2 * minor2 0 2 b3 w3 - minor2 0 3 b2 w2 * minor2 1 2 b3 w3

/-- The mixed pairing of the Plücker vectors of `span (b, b')` and `span (w, w')`. -/
def mixedPairing (b b' w w' : Fin 4 → ZMod 2) : ZMod 2 :=
  minor2 0 2 b b' * minor2 1 3 w w' + minor2 1 3 b b' * minor2 0 2 w w' +
    minor2 0 3 b b' * minor2 1 2 w w' + minor2 1 2 b b' * minor2 0 3 w w'

/-- The four orderings of the remaining pairs sum to the mixed pairing (characteristic `2`). -/
theorem flatY_swap_sum (b b' w w' : Fin 4 → ZMod 2) :
    flatY b w b' w' + flatY b' w b w' + flatY b w' b' w + flatY b' w' b w =
      mixedPairing b b' w w' := by
  unfold flatY mixedPairing minor2
  ring_nf
  reduce_mod_char

/-- A nonzero mixed pairing leaves one ordering of columns `2, 3` with `Y ≠ 0`. -/
theorem exists_flatY_ne (b b' w w' : Fin 4 → ZMod 2) (h : mixedPairing b b' w w' ≠ 0) :
    flatY b w b' w' ≠ 0 ∨ flatY b' w b w' ≠ 0 ∨ flatY b w' b' w ≠ 0 ∨ flatY b' w' b w ≠ 0 := by
  by_contra hc
  push Not at hc
  apply h
  rw [← flatY_swap_sum, hc.1, hc.2.1, hc.2.2.1, hc.2.2.2]
  ring

/-- The frame read in the coordinates of row `0` in the order `α`. -/
noncomputable def flatCoord (A : Fin 3 → Fin (3 + 1) → Fin (3 + 1) → ZMod 2)
    (α : Equiv.Perm (Fin 4)) (i : Fin 3) (k : Fin 4) : Fin 4 → ZMod 2 :=
  (colMat fun k => A 0 (α k))⁻¹ *ᵥ A i k

/-- **Case P-exchange at a frame.** If, in the coordinates of row `0` ordered by `α`, the orderings
`β`, `γ` of rows `1`, `2` satisfy the four conditions of `pFrame_good`, the frame has a
placement with independent column normals. -/
theorem r2'_three_of_flat (A : Fin 3 → Fin (3 + 1) → Fin (3 + 1) → ZMod 2)
    (hA : ∀ i, LinearIndependent (ZMod 2) (A i)) (α β γ : Equiv.Perm (Fin 4))
    (h0 : minor2 2 3 (flatCoord A α 1 (β 0)) (flatCoord A α 2 (γ 0)) = 0)
    (h1 : minor2 2 3 (flatCoord A α 1 (β 1)) (flatCoord A α 2 (γ 1)) = 0)
    (hX : minor2 1 3 (flatCoord A α 1 (β 0)) (flatCoord A α 2 (γ 0)) *
        minor2 0 2 (flatCoord A α 1 (β 1)) (flatCoord A α 2 (γ 1)) -
      minor2 1 2 (flatCoord A α 1 (β 0)) (flatCoord A α 2 (γ 0)) *
        minor2 0 3 (flatCoord A α 1 (β 1)) (flatCoord A α 2 (γ 1)) ≠ 0)
    (hY : flatY (flatCoord A α 1 (β 2)) (flatCoord A α 2 (γ 2)) (flatCoord A α 1 (β 3))
      (flatCoord A α 2 (γ 3)) ≠ 0) :
    ∃ σ : Fin 3 → Equiv.Perm (Fin (3 + 1)), LinearIndependent (ZMod 2) (columnNormal A σ) := by
  set M := colMat fun k => A 0 (α k) with hMdef
  have hM : M.det ≠ 0 := det_colMat_ne_zero ((hA 0).comp α α.injective)
  have hPM : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M (isUnit_iff_ne_zero.2 hM)
  have hP : (M⁻¹).det ≠ 0 := by
    have h := congrArg Matrix.det hPM
    rw [det_mul, det_one] at h
    exact left_ne_zero_of_mul_eq_one h
  have hα : ∀ k, M⁻¹ *ᵥ A 0 (α k) = Pi.single k 1 := by
    intro k
    rw [← colMat_mulVec_single (fun k => A 0 (α k)) k, mulVec_mulVec, ← hMdef, hPM, one_mulVec]
  refine ⟨![α, β, γ], linearIndependent_columnNormal_of_mulVec A _ M⁻¹ hP ?_⟩
  exact pFrame_good (fun i k => M⁻¹ *ᵥ A i k) ![α, β, γ] hα h0 h1 hX hY

/-- Case P-exchange with the block `Y` replaced by the mixed pairing of the remaining pairs. -/
theorem r2'_three_of_flat_mu (A : Fin 3 → Fin (3 + 1) → Fin (3 + 1) → ZMod 2)
    (hA : ∀ i, LinearIndependent (ZMod 2) (A i)) (α β γ : Equiv.Perm (Fin 4))
    (h0 : minor2 2 3 (flatCoord A α 1 (β 0)) (flatCoord A α 2 (γ 0)) = 0)
    (h1 : minor2 2 3 (flatCoord A α 1 (β 1)) (flatCoord A α 2 (γ 1)) = 0)
    (hX : minor2 1 3 (flatCoord A α 1 (β 0)) (flatCoord A α 2 (γ 0)) *
        minor2 0 2 (flatCoord A α 1 (β 1)) (flatCoord A α 2 (γ 1)) -
      minor2 1 2 (flatCoord A α 1 (β 0)) (flatCoord A α 2 (γ 0)) *
        minor2 0 3 (flatCoord A α 1 (β 1)) (flatCoord A α 2 (γ 1)) ≠ 0)
    (hμ : mixedPairing (flatCoord A α 1 (β 2)) (flatCoord A α 1 (β 3))
      (flatCoord A α 2 (γ 2)) (flatCoord A α 2 (γ 3)) ≠ 0) :
    ∃ σ : Fin 3 → Equiv.Perm (Fin (3 + 1)), LinearIndependent (ZMod 2) (columnNormal A σ) := by
  set s : Equiv.Perm (Fin 4) := Equiv.swap 2 3 with hs
  have s0 : s 0 = 0 := Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)
  have s1 : s 1 = 1 := Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)
  have s2 : s 2 = 3 := Equiv.swap_apply_left 2 3
  have s3 : s 3 = 2 := Equiv.swap_apply_right 2 3
  rcases exists_flatY_ne _ _ _ _ hμ with h | h | h | h
  · exact r2'_three_of_flat A hA α β γ h0 h1 hX h
  · refine r2'_three_of_flat A hA α (β * s) γ ?_ ?_ ?_ ?_
    · simp only [Equiv.Perm.mul_apply, s0]
      exact h0
    · simp only [Equiv.Perm.mul_apply, s1]
      exact h1
    · simp only [Equiv.Perm.mul_apply, s0, s1]
      exact hX
    · simp only [Equiv.Perm.mul_apply, s2, s3]
      exact h
  · refine r2'_three_of_flat A hA α β (γ * s) ?_ ?_ ?_ ?_
    · simp only [Equiv.Perm.mul_apply, s0]
      exact h0
    · simp only [Equiv.Perm.mul_apply, s1]
      exact h1
    · simp only [Equiv.Perm.mul_apply, s0, s1]
      exact hX
    · simp only [Equiv.Perm.mul_apply, s2, s3]
      exact h
  · refine r2'_three_of_flat A hA α (β * s) (γ * s) ?_ ?_ ?_ ?_
    · simp only [Equiv.Perm.mul_apply, s0]
      exact h0
    · simp only [Equiv.Perm.mul_apply, s1]
      exact h1
    · simp only [Equiv.Perm.mul_apply, s0, s1]
      exact hX
    · simp only [Equiv.Perm.mul_apply, s2, s3]
      exact h

/-- Case P-exchange for any row in the role of row `0` (a permutation `π` of the rows). -/
theorem r2'_three_of_flat_rows (A : Fin 3 → Fin (3 + 1) → Fin (3 + 1) → ZMod 2)
    (π : Equiv.Perm (Fin 3))
    (h : ∃ σ : Fin 3 → Equiv.Perm (Fin (3 + 1)),
      LinearIndependent (ZMod 2) (columnNormal (fun i => A (π i)) σ)) :
    ∃ σ : Fin 3 → Equiv.Perm (Fin (3 + 1)), LinearIndependent (ZMod 2) (columnNormal A σ) :=
  exists_columnNormal_of_perm_rows A π h


/-- The block `Y` by the points `z2`, `z3` of `P = span (e 0, e 1)` on the hyperplanes of columns
`2`, `3`: `z2 = x 3 • y_P + y 3 • x_P`, `z3 = x' 2 • y'_P + y' 2 • x'_P` (`_P` the coordinates
`0, 1`);
`Y ≠ 0` iff `z2`, `z3` are independent. -/
theorem flatY_eq_rule (x y x' y' : Fin 4 → ZMod 2) :
    flatY x y x' y' = (x 3 * y 1 + y 3 * x 1) * (x' 2 * y' 0 + y' 2 * x' 0) -
      (x 3 * y 0 + y 3 * x 0) * (x' 2 * y' 1 + y' 2 * x' 1) := by
  unfold flatY minor2
  ring_nf
  reduce_mod_char

/-- The block `X` at a mixed plane: column `0` holds `e 0`, a vector `b` of `P` and `y`, column
`1` holds `e 1`, `x` and a vector `w` of `P`; then `X = b 1 * w 0 * m23 (x, y)`. -/
theorem flatX_mixed (b w x y : Fin 4 → ZMod 2) (hb2 : b 2 = 0) (hb3 : b 3 = 0) (hw2 : w 2 = 0)
    (hw3 : w 3 = 0) :
    minor2 1 3 b y * minor2 0 2 x w - minor2 1 2 b y * minor2 0 3 x w =
      b 1 * w 0 * minor2 2 3 x y := by
  unfold minor2
  rw [hb2, hb3, hw2, hw3]
  ring_nf
  reduce_mod_char

/-- **The mixed-plane family is blind.** Case P-exchange with a mixed plane `U = span (e 0, e 1)` (a
vector of row `1` in column `0`, a vector of row `2` in column `1`, both in `U`): the other three
vectors `x1, x2, x3` of row `1` and `y1, y2, y3` of row `2` are placed by choosing `x i` for
column `1`, `y j` for column `0` (block `X = m23 (x i, y j)`) and the remaining pairs for
columns `2, 3`. The sum of `X * Y` over the whole family (nine choices, four orderings each,
`flatY_swap_sum`) vanishes identically in characteristic `2`: a parity count over this family is
no certificate. -/
theorem mixed_family_sum_eq_zero (x1 x2 x3 y1 y2 y3 : Fin 4 → ZMod 2) :
    minor2 2 3 x1 y1 * mixedPairing x2 x3 y2 y3 + minor2 2 3 x1 y2 * mixedPairing x2 x3 y1 y3 +
      minor2 2 3 x1 y3 * mixedPairing x2 x3 y1 y2 +
    (minor2 2 3 x2 y1 * mixedPairing x1 x3 y2 y3 + minor2 2 3 x2 y2 * mixedPairing x1 x3 y1 y3 +
      minor2 2 3 x2 y3 * mixedPairing x1 x3 y1 y2) +
    (minor2 2 3 x3 y1 * mixedPairing x1 x2 y2 y3 + minor2 2 3 x3 y2 * mixedPairing x1 x2 y1 y3 +
      minor2 2 3 x3 y3 * mixedPairing x1 x2 y1 y2) = 0 := by
  unfold mixedPairing minor2
  ring_nf
  reduce_mod_char

end RotaBinary
