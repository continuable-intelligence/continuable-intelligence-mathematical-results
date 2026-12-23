import RotaBinary.JointLawLift
import RotaBinary.ColumnCoord

/-!
# A good placement of the frame `jlaw_psi` by the dual law

By the coordinate criterion `linearIndependent_columnNormal_iff_coord`, a placement `σ` is good
iff its columns are independent and an invertible `g` sends every entry of column `c` to a vector
with coordinate `c` zero; the rows of `g` are the dual functionals of a basis `v`. On the frame
`jlaw_psi` (four bases of `𝔽₂⁵` built from `𝔽₂[x] / (x⁵ - 1)`, every flat of it in the strata
`z2 ≤ 1` by `jlaw_occ_le_one`) the law is `g = 1` (`v` the standard basis, row `0` of the
frame) with the shifts `σ i c = c + t i`, `t = (1, 2, 2, 2)`: the frame is `Z/5`-equivariant, so
column `c` is `xᶜ` times column `0`.

* `jlaw_psi_shift_zero`: every entry of column `c` has coordinate `c` zero.
* `jlaw_psi_shift_indep`: every column is linearly independent.
* **`jlaw_psi_good`**: the frame `jlaw_psi` has a placement with independent column normals.

This settles one frame of the strata `z2 ≤ 1`; a general frame of these strata asks for a law
choosing the basis `v`.

## decide sites

All on the one fixed frame `jlaw_psi` with the fixed shifts `jlaw_shift` (constant size):
`jlaw_psi_shift_zero` (the `4 × 5` coordinates `jlaw_psi i (c + t i) c`) and
`jlaw_psi_shift_coef` (the coefficient form of the independence of the five columns, four
coefficients in `ZMod 2` and five coordinates per column). No table over flats, placements, bases
or frames.
-/

set_option autoImplicit false

namespace RotaBinary

/-- The shifts of the witness placement on `jlaw_psi`: slot `c + t i` of row `i` in column `c`. -/
def jlaw_shift : Fin 4 → Fin 5 := ![1, 2, 2, 2]

/-- Every entry of column `c` has coordinate `c` zero (decide site). -/
theorem jlaw_psi_shift_zero :
    ∀ (i : Fin 4) (c : Fin 5), jlaw_psi i (c + jlaw_shift i) c = 0 := by
  decide

/-- The independence of column `c` in coefficient form (decide site). -/
theorem jlaw_psi_shift_coef : ∀ (c : Fin 5) (a0 a1 a2 a3 : ZMod 2),
    (∀ m : Fin 5, a0 * jlaw_psi 0 (c + jlaw_shift 0) m + a1 * jlaw_psi 1 (c + jlaw_shift 1) m +
      a2 * jlaw_psi 2 (c + jlaw_shift 2) m + a3 * jlaw_psi 3 (c + jlaw_shift 3) m = 0) →
      a0 = 0 ∧ a1 = 0 ∧ a2 = 0 ∧ a3 = 0 := by
  decide

/-- Every column of the shift placement is linearly independent. -/
theorem jlaw_psi_shift_indep (c : Fin 5) :
    LinearIndependent (ZMod 2) fun i => jlaw_psi i (c + jlaw_shift i) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have hm : ∀ m : Fin 5, g 0 * jlaw_psi 0 (c + jlaw_shift 0) m +
      g 1 * jlaw_psi 1 (c + jlaw_shift 1) m + g 2 * jlaw_psi 2 (c + jlaw_shift 2) m +
      g 3 * jlaw_psi 3 (c + jlaw_shift 3) m = 0 := by
    intro m
    have h := congrFun hg m
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_four,
      Pi.zero_apply] at h
    exact h
  obtain ⟨h0, h1, h2, h3⟩ := jlaw_psi_shift_coef c (g 0) (g 1) (g 2) (g 3) hm
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3

/-- **A good placement of `jlaw_psi`.** The shift placement `σ i c = c + t i` has linearly
independent column normals, by the coordinate criterion with `g = 1`. -/
theorem jlaw_psi_good :
    ∃ σ : Fin 4 → Equiv.Perm (Fin 5), LinearIndependent (ZMod 2) (columnNormal jlaw_psi σ) := by
  refine ⟨fun i => Equiv.addRight (jlaw_shift i), ?_⟩
  rw [linearIndependent_columnNormal_iff_coord]
  refine ⟨fun c => jlaw_psi_shift_indep c, 1, by simp, fun i c => ?_⟩
  rw [Matrix.one_mulVec]
  exact jlaw_psi_shift_zero i c

end RotaBinary
