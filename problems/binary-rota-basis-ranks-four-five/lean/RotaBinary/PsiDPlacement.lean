import RotaBinary.JointLawLift
import RotaBinary.ColumnCoord

/-!
# A good placement of the frame `jlaw_psiD` (Ψ') one transvection off the frame

On the frame `jlaw_psiD`
every pivot (the coordinate map of a row) fails: the sum of rows `0`, `1`, `2` is the vector
`u = (1, 1, 1, 1, 1)` of row `3` and the sum of row `3` is `e₄` of row `0`.
The coordinate map `transvection04` of the basis `(e₀, e₁, e₂, e₃, e₄ + e₀)` (row `0`
with one vector transvected) admits a placement with independent columns, so the frame has
independent column normals.

* `transvection04_mulVec`: `(transvection04 *ᵥ y) c` is `y 0 + y 4` at `c = 0` and `y c` elsewhere.
* `transvection04_det_ne_zero`: `transvection04` is invertible
  (`transvection04 * transvection04 = 1`).
* **`psiD_columnNormal_indep`**: `∃ σ, LinearIndependent (ZMod 2) (columnNormal jlaw_psiD σ)`.

A witness on one frame: it refutes the reading that `g` must lie
far outside the frame, not a law over the class.

## decide sites

All on the one fixed frame `jlaw_psiD` with the fixed placement `psiD_place` (constant
size): the inverse tables of the four permutations, the `4 × 5` zero coordinates, and the
coefficient form of the independence of the five columns.
-/

set_option autoImplicit false

namespace RotaBinary

open Matrix

/-- The coordinate map of the basis `(e₀, e₁, e₂, e₃, e₄ + e₀)`. -/
def transvection04 : Matrix (Fin 5) (Fin 5) (ZMod 2) :=
  Matrix.of fun r m => if r = m ∨ (r = 0 ∧ m = 4) then 1 else 0

theorem transvection04_mulVec (y : Fin 5 → ZMod 2) (c : Fin 5) :
    (transvection04 *ᵥ y) c = if c = 0 then y 0 + y 4 else y c := by
  fin_cases c <;> simp [transvection04, mulVec, dotProduct, Fin.sum_univ_five]

theorem transvection04_mul_self : transvection04 * transvection04 = 1 := by
  ext r m
  fin_cases r <;> fin_cases m <;>
    simp [transvection04, Matrix.mul_apply, Fin.sum_univ_five, CharTwo.add_self_eq_zero]

theorem transvection04_det_ne_zero : transvection04.det ≠ 0 := by
  intro h0
  have h := congrArg Matrix.det transvection04_mul_self
  rw [det_mul, det_one, h0, zero_mul] at h
  exact zero_ne_one h

/-- The placement: slot `psiD_place i c` of row `i` in column `c`. -/
def psiD_place : Fin 4 → Fin 5 → Fin 5 :=
  ![![3, 4, 1, 2, 0], ![3, 2, 4, 0, 1], ![0, 3, 4, 2, 1], ![4, 2, 0, 1, 3]]

/-- The inverse tables. -/
def psiD_placeInv : Fin 4 → Fin 5 → Fin 5 :=
  ![![4, 2, 3, 0, 1], ![3, 4, 1, 0, 2], ![0, 4, 3, 1, 2], ![2, 3, 1, 4, 0]]

theorem psiD_placeInv_place : ∀ (i : Fin 4) (x : Fin 5), psiD_placeInv i (psiD_place i x) = x := by
  decide

theorem psiD_place_placeInv : ∀ (i : Fin 4) (x : Fin 5), psiD_place i (psiD_placeInv i x) = x := by
  decide

/-- The placement as permutations. -/
def psiD_placePerm (i : Fin 4) : Equiv.Perm (Fin 5) where
  toFun := psiD_place i
  invFun := psiD_placeInv i
  left_inv := psiD_placeInv_place i
  right_inv := psiD_place_placeInv i

/-- Every entry of column `c` has coordinate `c` zero after `transvection04` (decide site). -/
theorem psiD_place_zero : ∀ (i : Fin 4) (c : Fin 5),
    (if c = 0 then jlaw_psiD i (psiD_place i c) 0 + jlaw_psiD i (psiD_place i c) 4
      else jlaw_psiD i (psiD_place i c) c) = 0 := by
  decide

/-- The independence of column `c` in coefficient form (decide site). -/
theorem psiD_place_coef : ∀ (c : Fin 5) (a0 a1 a2 a3 : ZMod 2),
    (∀ m : Fin 5, a0 * jlaw_psiD 0 (psiD_place 0 c) m +
      a1 * jlaw_psiD 1 (psiD_place 1 c) m + a2 * jlaw_psiD 2 (psiD_place 2 c) m +
      a3 * jlaw_psiD 3 (psiD_place 3 c) m = 0) →
      a0 = 0 ∧ a1 = 0 ∧ a2 = 0 ∧ a3 = 0 := by
  decide

theorem psiD_place_indep (c : Fin 5) :
    LinearIndependent (ZMod 2) fun i => jlaw_psiD i (psiD_placePerm i c) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have hm : ∀ m : Fin 5, g 0 * jlaw_psiD 0 (psiD_place 0 c) m +
      g 1 * jlaw_psiD 1 (psiD_place 1 c) m + g 2 * jlaw_psiD 2 (psiD_place 2 c) m +
      g 3 * jlaw_psiD 3 (psiD_place 3 c) m = 0 := by
    intro m
    have h := congrFun hg m
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_four,
      Pi.zero_apply] at h
    exact h
  obtain ⟨h0, h1, h2, h3⟩ := psiD_place_coef c (g 0) (g 1) (g 2) (g 3) hm
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3

/-- **Witness on Ψ'.** The frame `jlaw_psiD` has a placement with linearly independent column
normals, by the coordinate criterion with `g = transvection04`. -/
theorem psiD_columnNormal_indep :
    ∃ σ : Fin 4 → Equiv.Perm (Fin 5), LinearIndependent (ZMod 2) (columnNormal jlaw_psiD σ) := by
  refine ⟨psiD_placePerm, ?_⟩
  rw [linearIndependent_columnNormal_iff_coord]
  refine ⟨fun c => psiD_place_indep c, transvection04, transvection04_det_ne_zero, fun i c => ?_⟩
  rw [transvection04_mulVec]
  exact psiD_place_zero i c

end RotaBinary
