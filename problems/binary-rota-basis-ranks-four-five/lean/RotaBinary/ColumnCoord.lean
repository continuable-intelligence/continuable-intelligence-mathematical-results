import RotaBinary.ColumnKernel

/-!
# Independent column normals in coordinates

`linearIndependent_columnNormal_iff_coord`: the column normals of a placement `σ` of `n` bases of
`𝔽₂ⁿ⁺¹` are linearly independent iff every column is independent and some invertible matrix `g`
sends every entry placed in column `c` to a vector whose coordinate `c` is zero. In the coordinates
of `g` the question `R2'` becomes: every row `g A i` has a zero transversal (a permutation avoiding
the nonzero entries, Frobenius-Koenig), with independent columns. The matrix `g` is the normal
matrix itself (rows `normal` of the columns); conversely a row of an invertible `g` that vanishes on
an independent column is its normal (`normal_eq_of_dot`, uniqueness over `𝔽₂`).
-/

set_option autoImplicit false

namespace RotaBinary

open Matrix Finset

variable {n : ℕ}

/-- **Coordinate criterion.** -/
theorem linearIndependent_columnNormal_iff_coord (A : Fin n → Fin (n + 1) → Fin (n + 1) → ZMod 2)
    (σ : Fin n → Equiv.Perm (Fin (n + 1))) :
    LinearIndependent (ZMod 2) (columnNormal A σ) ↔
      (∀ c, LinearIndependent (ZMod 2) fun i => A i (σ i c)) ∧
        ∃ g : Matrix (Fin (n + 1)) (Fin (n + 1)) (ZMod 2), g.det ≠ 0 ∧
          ∀ i c, (g *ᵥ A i (σ i c)) c = 0 := by
  constructor
  · intro hli
    refine ⟨((linearIndependent_columnNormal_iff A σ).1 hli).1, Matrix.of (columnNormal A σ),
      (linearIndependent_iff_det_ne_zero _).1 hli, fun i c => ?_⟩
    have h := dot_normal_row (fun i => A i (σ i c)) i
    simp only [mulVec, dotProduct, of_apply, columnNormal]
    rw [← h]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  · rintro ⟨hind, g, hdet, hg⟩
    have hrows : LinearIndependent (ZMod 2) fun c => g c :=
      (linearIndependent_iff_det_ne_zero g).2 hdet
    have hN : ∀ c, columnNormal A σ c = g c := by
      intro c
      refine normal_eq_of_dot (hind c) (g c) (hrows.ne_zero c) fun i => ?_
      have h := hg i c
      simp only [mulVec, dotProduct] at h
      rw [← h]
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    have heq : columnNormal A σ = fun c => g c := funext hN
    rw [heq]
    exact hrows

end RotaBinary
