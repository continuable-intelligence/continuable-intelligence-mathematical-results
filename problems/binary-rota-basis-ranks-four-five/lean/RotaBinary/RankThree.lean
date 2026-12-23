import RotaBinary.RungTwoPrime
import RotaBinary.ColumnCoord
import RotaBinary.LowRank

/-!
# Rank three: property `R2` in dimension three and binary Rota at rank three

`r2'_two : R2' 2`: two bases of `𝔽₂³` admit a placement whose column normals are linearly
independent. With `vectorStatementAt_of_r2'` this gives `vectorStatementAt_three` (Rota's basis
conjecture for `𝔽₂³`, all frames), and the target of this project reduces to ranks `n ≥ 4`
(`vectorStatement_iff_four_le`).

The certificate is uniform (no listing of bases, frames or placements):

* `exists_zero_coord`: some vector `b y` of the second basis has a zero coordinate `x` in the
  first basis (otherwise every `b y` is the sum of the first basis, and `b 0 = b 1`);
* The frame is moved by the invertible matrix `P` that sends the first basis, reindexed by
  `swap 0 x`, to the coordinate basis (`linearIndependent_columnNormal_of_mulVec`: independence of
  the column normals survives an invertible change of coordinates, by the coordinate criterion
  `linearIndependent_columnNormal_iff_coord`); the zero cell moves to `(0, 0)`;
* `det_columnNormal_std_add`: on the coordinate frame `(e, m)` the normal determinants of the two
  placements `(1, 1)` and `(1, swap 1 2)` add up to `det m + m₀₀ (m₁₁ m₂₂ + m₁₂ m₂₁)`; the two
  placements put the cell `(0, 0)` in the same column and between them their other cyclic terms
  cover every term of `det m` except the two through `(0, 0)`. With `m₀₀ = 0` and `det m = 1` one
  of the two placements has a nonzero normal determinant (`r2'_two_std`).
-/

set_option autoImplicit false

namespace RotaBinary

open Matrix Finset

/-- The matrix whose columns are `v 0, v 1, …`. -/
def colMat {m : ℕ} (v : Fin m → Fin m → ZMod 2) : Matrix (Fin m) (Fin m) (ZMod 2) :=
  Matrix.of fun r k => v k r

/-- Independent columns give a nonzero determinant. -/
theorem det_colMat_ne_zero {m : ℕ} {v : Fin m → Fin m → ZMod 2}
    (hv : LinearIndependent (ZMod 2) v) : (colMat v).det ≠ 0 := by
  have h := (linearIndependent_iff_det_ne_zero (Matrix.of v)).1 hv
  rwa [← Matrix.det_transpose] at h

/-- Column `k` of `colMat v` is `v k`. -/
theorem colMat_mulVec_single {m : ℕ} (v : Fin m → Fin m → ZMod 2) (k : Fin m) :
    colMat v *ᵥ Pi.single k 1 = v k := by
  ext r
  simp [colMat, mulVec, dotProduct, Pi.single_apply]

/-- Reindexing the columns and the coefficients by one permutation leaves the combination
unchanged. -/
theorem colMat_mulVec_comp {m : ℕ} (v : Fin m → Fin m → ZMod 2) (τ : Equiv.Perm (Fin m))
    (w : Fin m → ZMod 2) :
    colMat (fun k => v (τ k)) *ᵥ (fun k => w (τ k)) = colMat v *ᵥ w := by
  ext r
  simp only [colMat, mulVec, dotProduct, of_apply]
  exact Equiv.sum_comp τ (fun k => v k r * w k)

/-- `colMat` of the images under `P` is `P * colMat v`. -/
theorem colMat_mulVec_left {m : ℕ} (P : Matrix (Fin m) (Fin m) (ZMod 2))
    (v : Fin m → Fin m → ZMod 2) : colMat (fun k => P *ᵥ v k) = P * colMat v := by
  ext r k
  simp [colMat, mulVec, dotProduct, Matrix.mul_apply]

/-- The standard frame of `𝔽₂³` beside a second row `m`. -/
def stdFrame (m : Fin 3 → Fin 3 → ZMod 2) : Fin 2 → Fin 3 → Fin 3 → ZMod 2 :=
  ![fun k => Pi.single k 1, m]

/-- The normal of two vectors of `𝔽₂³` as an explicit `3 × 3` determinant. -/
theorem normal_two (v : Fin 2 → Fin 3 → ZMod 2) (j : Fin 3) :
    normal v j = Matrix.det !![v 0 0, v 0 1, v 0 2; v 1 0, v 1 1, v 1 2;
      (Pi.single j 1 : Fin 3 → ZMod 2) 0, (Pi.single j 1 : Fin 3 → ZMod 2) 1,
      (Pi.single j 1 : Fin 3 → ZMod 2) 2] := by
  unfold normal
  congr 1
  ext r k
  fin_cases r <;> fin_cases k <;> rfl

/-- `Matrix.det_fin_three` stated at the index type `Fin (2 + 1)` of the normal matrices. -/
theorem det_three (A : Matrix (Fin (2 + 1)) (Fin (2 + 1)) (ZMod 2)) :
    A.det = A 0 0 * A 1 1 * A 2 2 - A 0 0 * A 1 2 * A 2 1 - A 0 1 * A 1 0 * A 2 2 +
      A 0 1 * A 1 2 * A 2 0 + A 0 2 * A 1 0 * A 2 1 - A 0 2 * A 1 1 * A 2 0 :=
  Matrix.det_fin_three A

/-- **The pair identity** on the coordinate frame `(e, m)` of `𝔽₂³`: the normal determinants of
the placements `(1, 1)` and `(1, swap 1 2)` add up to `det m` up to the terms through the cell
`(0, 0)`. A fixed polynomial identity in the nine entries of `m` (`ring_nf`, then reduction modulo
`2`). -/
theorem det_columnNormal_std_add (m : Fin 3 → Fin 3 → ZMod 2) :
    (Matrix.of (columnNormal (stdFrame m) fun _ => 1)).det +
      (Matrix.of (columnNormal (stdFrame m) ![1, Equiv.swap 1 2])).det =
      (colMat m).det + m 0 0 * (m 1 1 * m 2 2 + m 1 2 * m 2 1) := by
  simp only [det_three, of_apply, columnNormal, normal_two, colMat, stdFrame]
  simp [Equiv.swap_apply_def]
  ring_nf
  reduce_mod_char

/-- Property `R2` at dimension three on a coordinate frame whose second basis has a zero cell at
`(0, 0)`. -/
theorem r2'_two_std (m : Fin 3 → Fin 3 → ZMod 2) (hm : (colMat m).det ≠ 0) (h00 : m 0 0 = 0) :
    ∃ σ : Fin 2 → Equiv.Perm (Fin 3),
      LinearIndependent (ZMod 2) (columnNormal (stdFrame m) σ) := by
  have hk := det_columnNormal_std_add m
  rw [h00, zero_mul, add_zero] at hk
  by_cases h1 : (Matrix.of (columnNormal (stdFrame m) fun _ => 1)).det = 0
  · refine ⟨![1, Equiv.swap 1 2],
      (linearIndependent_iff_det_ne_zero (Matrix.of (columnNormal _ _))).2 ?_⟩
    rw [h1, zero_add] at hk
    rw [hk]
    exact hm
  · exact ⟨fun _ => 1, (linearIndependent_iff_det_ne_zero (Matrix.of (columnNormal _ _))).2 h1⟩

/-- **Change of coordinates.** If the frame moved by an invertible `P` has independent column
normals for `σ`, so has the original frame (the normal matrix of the original frame is `g * P`). -/
theorem linearIndependent_columnNormal_of_mulVec {n : ℕ}
    (A : Fin n → Fin (n + 1) → Fin (n + 1) → ZMod 2) (σ : Fin n → Equiv.Perm (Fin (n + 1)))
    (P : Matrix (Fin (n + 1)) (Fin (n + 1)) (ZMod 2)) (hP : P.det ≠ 0)
    (h : LinearIndependent (ZMod 2) (columnNormal (fun i k => P *ᵥ A i k) σ)) :
    LinearIndependent (ZMod 2) (columnNormal A σ) := by
  rw [linearIndependent_columnNormal_iff_coord] at h ⊢
  obtain ⟨hind, g, hg, hz⟩ := h
  refine ⟨fun c => LinearIndependent.of_comp (Matrix.mulVecLin P) (hind c), g * P, ?_,
    fun i c => ?_⟩
  · rw [det_mul]
    exact mul_ne_zero hg hP
  · rw [← mulVec_mulVec]
    exact hz i c

/-- **Zero cell.** For two bases `a`, `b` of `𝔽₂³` some `b y` has a zero coordinate `x` in the
basis `a`: an invertible matrix over `𝔽₂` is not the all-ones matrix. -/
theorem exists_zero_coord (a b : Fin 3 → Fin 3 → ZMod 2) (ha : LinearIndependent (ZMod 2) a)
    (hb : LinearIndependent (ZMod 2) b) :
    ∃ x y : Fin 3, ∃ w : Fin 3 → ZMod 2, colMat a *ᵥ w = b y ∧ w x = 0 := by
  have hu : IsUnit (colMat a).det := isUnit_iff_ne_zero.2 (det_colMat_ne_zero ha)
  have hw : ∀ y, colMat a *ᵥ ((colMat a)⁻¹ *ᵥ b y) = b y := fun y => by
    rw [mulVec_mulVec, mul_nonsing_inv _ hu, one_mulVec]
  by_contra hne
  push Not at hne
  have hone : ∀ y x, ((colMat a)⁻¹ *ᵥ b y) x = 1 := fun y x =>
    zmod_two_eq_one_of_ne_zero _ (hne x y _ (hw y))
  have h01 : b 0 = b 1 := by
    rw [← hw 0, ← hw 1]
    congr 1
    funext x
    rw [hone, hone]
  exact absurd (hb.injective h01) zero_ne_one

/-- **Property `R2` in dimension three** (`R2' 2`): two bases of `𝔽₂³` admit a placement with
linearly independent column normals. -/
theorem r2'_two : R2' 2 := by
  intro A hA
  obtain ⟨x, y, w, hw, hwx⟩ := exists_zero_coord (A 0) (A 1) (hA 0) (hA 1)
  let τ : Fin 2 → Equiv.Perm (Fin 3) := ![Equiv.swap 0 x, Equiv.swap 0 y]
  let A' : Fin 2 → Fin 3 → Fin 3 → ZMod 2 := fun i k => A i (τ i k)
  have hA' : ∀ i, LinearIndependent (ZMod 2) (A' i) := fun i => (hA i).comp _ (τ i).injective
  have hdet0 : (colMat (A' 0)).det ≠ 0 := det_colMat_ne_zero (hA' 0)
  let P := (colMat (A' 0))⁻¹
  have hPdet : P.det ≠ 0 :=
    (isUnit_nonsing_inv_det _ (isUnit_iff_ne_zero.2 hdet0)).ne_zero
  have hPA : ∀ u, P *ᵥ (colMat (A' 0) *ᵥ u) = u := fun u => by
    rw [mulVec_mulVec, nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hdet0), one_mulVec]
  have hstd : ∀ k, P *ᵥ A' 0 k = Pi.single k 1 := fun k => by
    rw [← colMat_mulVec_single (A' 0) k, hPA]
  let m : Fin 3 → Fin 3 → ZMod 2 := fun k => P *ᵥ A' 1 k
  have hm : (colMat m).det ≠ 0 := by
    rw [colMat_mulVec_left, det_mul]
    exact mul_ne_zero hPdet (det_colMat_ne_zero (hA' 1))
  have hm00 : m 0 0 = 0 := by
    have h1 : A' 1 0 = colMat (A' 0) *ᵥ (fun k => w (Equiv.swap 0 x k)) := by
      have hc := colMat_mulVec_comp (A 0) (Equiv.swap 0 x) w
      rw [hw] at hc
      rw [show A' 0 = fun k => A 0 (Equiv.swap 0 x k) from rfl, hc]
      simp [A', τ]
    simp only [m]
    rw [h1, hPA]
    simpa using hwx
  have hframe : (fun i k => P *ᵥ A' i k) = stdFrame m := by
    funext i k
    fin_cases i
    · simp [stdFrame, hstd]
    · rfl
  obtain ⟨σ, hσ⟩ := r2'_two_std m hm hm00
  refine ⟨fun i => τ i * σ i, ?_⟩
  exact linearIndependent_columnNormal_of_mulVec A' σ P hPdet (by rw [hframe]; exact hσ)

/-- **Binary Rota at rank three**: every three bases of `𝔽₂³` form a grid with independent
columns. Rank three is known (Chan); this proof is the argument through `R2'`. -/
theorem vectorStatementAt_three : VectorStatementAt 3 := vectorStatementAt_of_r2' r2'_two

/-- The target reduces to ranks at least four. -/
theorem vectorStatement_iff_four_le :
    VectorStatement ↔ ∀ n, 4 ≤ n → VectorStatementAt n := by
  rw [vectorStatement_iff_three_le]
  refine ⟨fun h n hn => h n (by omega), fun h n hn => ?_⟩
  rcases Nat.lt_or_ge n 4 with h4 | h4
  · obtain rfl : n = 3 := by omega
    exact vectorStatementAt_three
  · exact h n h4

end RotaBinary
