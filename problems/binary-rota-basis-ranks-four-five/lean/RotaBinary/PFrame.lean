import RotaBinary.UFrame

/-!
# The flat frame: one pair plane of the coordinate row, triangular normals

Row `0` is the coordinate basis placed in order
(`e c` in column `c`), so the pair plane `P = span (e 0, e 1)` lies in the hyperplanes of
columns `0, 1` as soon as their normals vanish on `e 1`, `e 0` respectively. With
`b c`, `w c` the entries of rows `1, 2` in column `c` and `m i j` the `2 × 2` minor on the
coordinates `i, j` (`minor2`), the normal matrix is
```
  0 0 -m13 (b0,w0) m12 (b0,w0)
  0 0 -m03 (b1,w1) m02 (b1,w1)
  m13 (b2,w2) -m03 (b2,w2) 0 m01 (b2,w2)
  m12 (b3,w3) -m02 (b3,w3) m01 (b3,w3) 0
```
once `m23 (b0, w0) = 0` and `m23 (b1, w1) = 0` (columns `0, 1` contain `P`). Its upper left
block is zero, so its determinant is the product of the two `2 × 2` blocks: the block `X` (the
normals of columns `0, 1` on `V / P`) and the block `Y` (the normals of columns `2, 3` restricted
to `P`). `pFrame_good`: both blocks invertible give independent column normals.

Every placement with independent normals has this shape for `P = H 0 ∩ H 1`; the
frames of `uFrame_good` and `splitFrame_good` are the cases where rows `1` and `2` also put
vectors of `P` in columns `0, 1`.
-/

set_option autoImplicit false

namespace RotaBinary

open Matrix

/-- The `2 × 2` minor of two vectors of `𝔽₂⁴` on the coordinates `i, j`. -/
def minor2 (i j : Fin 4) (x y : Fin 4 → ZMod 2) : ZMod 2 := x i * y j - x j * y i

/-- `e k` and two vectors with a nonzero minor on two other coordinates are independent. -/
theorem li_single_minor (k i j : Fin 4) (hki : k ≠ i) (hkj : k ≠ j) (u v : Fin 4 → ZMod 2)
    (h : minor2 i j u v ≠ 0) :
    LinearIndependent (ZMod 2) ![(Pi.single k 1 : Fin 4 → ZMod 2), u, v] := by
  rw [Fintype.linearIndependent_iff]
  intro t ht
  have ei : t 1 * u i + t 2 * v i = 0 := by
    simpa [Fin.sum_univ_three, hki.symm, Pi.single_apply] using congrFun ht i
  have ej : t 1 * u j + t 2 * v j = 0 := by
    simpa [Fin.sum_univ_three, hkj.symm, Pi.single_apply] using congrFun ht j
  have ek : t 0 + t 1 * u k + t 2 * v k = 0 := by
    simpa [Fin.sum_univ_three, Pi.single_apply] using congrFun ht k
  have h1 : t 1 * minor2 i j u v = 0 := by
    unfold minor2
    linear_combination v j * ei - v i * ej
  have h2 : t 2 * minor2 i j u v = 0 := by
    unfold minor2
    linear_combination u i * ej - u j * ei
  have h1' := (mul_eq_zero.1 h1).resolve_right h
  have h2' := (mul_eq_zero.1 h2).resolve_right h
  have h0 : t 0 = 0 := by
    rw [h1', h2', zero_mul, zero_mul, add_zero, add_zero] at ek
    exact ek
  intro r
  fin_cases r
  · exact h0
  · exact h1'
  · exact h2'

/-- Determinant of the block shape of the flat frame. -/
theorem det_flat_shape (p q r s t u v x y z : ZMod 2) :
    (Matrix.of ![![0, 0, p, q], ![0, 0, r, s], ![t, u, 0, v], ![x, y, z, 0]]).det =
      (p * s - q * r) * (t * y - u * x) := by
  rw [det_laplace_four]
  simp [d01, d23]
  ring

/-- Row `0` of the flat normal matrix vanishes on `e 0`, `b`, `w` when `minor2 2 3 b w = 0`. -/
theorem flat_row0 (b w : Fin 4 → ZMod 2) (h : minor2 2 3 b w = 0) :
    ![0, 0, -minor2 1 3 b w, minor2 1 2 b w] ⬝ᵥ Pi.single 0 1 = 0 ∧
      ![0, 0, -minor2 1 3 b w, minor2 1 2 b w] ⬝ᵥ b = 0 ∧
      ![0, 0, -minor2 1 3 b w, minor2 1 2 b w] ⬝ᵥ w = 0 := by
  unfold minor2 at h ⊢
  refine ⟨by simp [dotProduct, Fin.sum_univ_four], ?_, ?_⟩
  · simp only [dotProduct, Fin.sum_univ_four]
    simp
    linear_combination (-(b 1)) * h
  · simp only [dotProduct, Fin.sum_univ_four]
    simp
    linear_combination (-(w 1)) * h

/-- Row `1` of the flat normal matrix vanishes on `e 1`, `b`, `w` when `minor2 2 3 b w = 0`. -/
theorem flat_row1 (b w : Fin 4 → ZMod 2) (h : minor2 2 3 b w = 0) :
    ![0, 0, -minor2 0 3 b w, minor2 0 2 b w] ⬝ᵥ Pi.single 1 1 = 0 ∧
      ![0, 0, -minor2 0 3 b w, minor2 0 2 b w] ⬝ᵥ b = 0 ∧
      ![0, 0, -minor2 0 3 b w, minor2 0 2 b w] ⬝ᵥ w = 0 := by
  unfold minor2 at h ⊢
  refine ⟨by simp [dotProduct, Fin.sum_univ_four], ?_, ?_⟩
  · simp only [dotProduct, Fin.sum_univ_four]
    simp
    linear_combination (-(b 0)) * h
  · simp only [dotProduct, Fin.sum_univ_four]
    simp
    linear_combination (-(w 0)) * h

/-- Row `2` of the flat normal matrix vanishes on `e 2`, `b`, `w`. -/
theorem flat_row2 (b w : Fin 4 → ZMod 2) :
    ![minor2 1 3 b w, -minor2 0 3 b w, 0, minor2 0 1 b w] ⬝ᵥ Pi.single 2 1 = 0 ∧
      ![minor2 1 3 b w, -minor2 0 3 b w, 0, minor2 0 1 b w] ⬝ᵥ b = 0 ∧
      ![minor2 1 3 b w, -minor2 0 3 b w, 0, minor2 0 1 b w] ⬝ᵥ w = 0 := by
  unfold minor2
  refine ⟨by simp [dotProduct, Fin.sum_univ_four], ?_, ?_⟩
  · simp only [dotProduct, Fin.sum_univ_four]
    simp
    ring
  · simp only [dotProduct, Fin.sum_univ_four]
    simp
    ring

/-- Row `3` of the flat normal matrix vanishes on `e 3`, `b`, `w`. -/
theorem flat_row3 (b w : Fin 4 → ZMod 2) :
    ![minor2 1 2 b w, -minor2 0 2 b w, minor2 0 1 b w, 0] ⬝ᵥ Pi.single 3 1 = 0 ∧
      ![minor2 1 2 b w, -minor2 0 2 b w, minor2 0 1 b w, 0] ⬝ᵥ b = 0 ∧
      ![minor2 1 2 b w, -minor2 0 2 b w, minor2 0 1 b w, 0] ⬝ᵥ w = 0 := by
  unfold minor2
  refine ⟨by simp [dotProduct, Fin.sum_univ_four], ?_, ?_⟩
  · simp only [dotProduct, Fin.sum_univ_four]
    simp
    ring
  · simp only [dotProduct, Fin.sum_univ_four]
    simp
    ring

/-- **The flat frame.** -/
theorem pFrame_good (A : Fin 3 → Fin (3 + 1) → Fin (3 + 1) → ZMod 2)
    (σ : Fin 3 → Equiv.Perm (Fin (3 + 1))) (he : ∀ c, A 0 (σ 0 c) = Pi.single c 1)
    (h0 : minor2 2 3 (A 1 (σ 1 0)) (A 2 (σ 2 0)) = 0)
    (h1 : minor2 2 3 (A 1 (σ 1 1)) (A 2 (σ 2 1)) = 0)
    (hX : minor2 1 3 (A 1 (σ 1 0)) (A 2 (σ 2 0)) * minor2 0 2 (A 1 (σ 1 1)) (A 2 (σ 2 1)) -
      minor2 1 2 (A 1 (σ 1 0)) (A 2 (σ 2 0)) * minor2 0 3 (A 1 (σ 1 1)) (A 2 (σ 2 1)) ≠ 0)
    (hY : minor2 1 3 (A 1 (σ 1 2)) (A 2 (σ 2 2)) * minor2 0 2 (A 1 (σ 1 3)) (A 2 (σ 2 3)) -
      minor2 0 3 (A 1 (σ 1 2)) (A 2 (σ 2 2)) * minor2 1 2 (A 1 (σ 1 3)) (A 2 (σ 2 3)) ≠ 0) :
    LinearIndependent (ZMod 2) (columnNormal A σ) := by
  have hcol : ∀ c, (fun i => A i (σ i c)) = ![A 0 (σ 0 c), A 1 (σ 1 c), A 2 (σ 2 c)] := by
    intro c
    funext i
    fin_cases i <;> rfl
  have hX0 : minor2 1 3 (A 1 (σ 1 0)) (A 2 (σ 2 0)) ≠ 0 ∨
      minor2 1 2 (A 1 (σ 1 0)) (A 2 (σ 2 0)) ≠ 0 := by
    by_contra h
    push Not at h
    exact hX (by rw [h.1, h.2]; ring)
  have hX1 : minor2 0 2 (A 1 (σ 1 1)) (A 2 (σ 2 1)) ≠ 0 ∨
      minor2 0 3 (A 1 (σ 1 1)) (A 2 (σ 2 1)) ≠ 0 := by
    by_contra h
    push Not at h
    exact hX (by rw [h.1, h.2]; ring)
  have hY2 : minor2 1 3 (A 1 (σ 1 2)) (A 2 (σ 2 2)) ≠ 0 ∨
      minor2 0 3 (A 1 (σ 1 2)) (A 2 (σ 2 2)) ≠ 0 := by
    by_contra h
    push Not at h
    exact hY (by rw [h.1, h.2]; ring)
  have hY3 : minor2 0 2 (A 1 (σ 1 3)) (A 2 (σ 2 3)) ≠ 0 ∨
      minor2 1 2 (A 1 (σ 1 3)) (A 2 (σ 2 3)) ≠ 0 := by
    by_contra h
    push Not at h
    exact hY (by rw [h.1, h.2]; ring)
  set r0 : Fin 4 → ZMod 2 := ![0, 0, -minor2 1 3 (A 1 (σ 1 0)) (A 2 (σ 2 0)),
    minor2 1 2 (A 1 (σ 1 0)) (A 2 (σ 2 0))] with hr0
  set r1 : Fin 4 → ZMod 2 := ![0, 0, -minor2 0 3 (A 1 (σ 1 1)) (A 2 (σ 2 1)),
    minor2 0 2 (A 1 (σ 1 1)) (A 2 (σ 2 1))] with hr1
  set r2 : Fin 4 → ZMod 2 := ![minor2 1 3 (A 1 (σ 1 2)) (A 2 (σ 2 2)),
    -minor2 0 3 (A 1 (σ 1 2)) (A 2 (σ 2 2)), 0, minor2 0 1 (A 1 (σ 1 2)) (A 2 (σ 2 2))] with hr2
  set r3 : Fin 4 → ZMod 2 := ![minor2 1 2 (A 1 (σ 1 3)) (A 2 (σ 2 3)),
    -minor2 0 2 (A 1 (σ 1 3)) (A 2 (σ 2 3)), minor2 0 1 (A 1 (σ 1 3)) (A 2 (σ 2 3)), 0] with hr3
  have R0 := flat_row0 _ _ h0
  have R1 := flat_row1 _ _ h1
  have R2 := flat_row2 (A 1 (σ 1 2)) (A 2 (σ 2 2))
  have R3 := flat_row3 (A 1 (σ 1 3)) (A 2 (σ 2 3))
  rw [linearIndependent_columnNormal_iff_coord]
  refine ⟨fun c => ?_, Matrix.of ![r0, r1, r2, r3], ?_, fun i c => ?_⟩
  · rw [hcol, he]
    fin_cases c
    · rcases hX0 with h | h
      · exact li_single_minor 0 1 3 (by decide) (by decide) _ _ h
      · exact li_single_minor 0 1 2 (by decide) (by decide) _ _ h
    · rcases hX1 with h | h
      · exact li_single_minor 1 0 2 (by decide) (by decide) _ _ h
      · exact li_single_minor 1 0 3 (by decide) (by decide) _ _ h
    · rcases hY2 with h | h
      · exact li_single_minor 2 1 3 (by decide) (by decide) _ _ h
      · exact li_single_minor 2 0 3 (by decide) (by decide) _ _ h
    · rcases hY3 with h | h
      · exact li_single_minor 3 0 2 (by decide) (by decide) _ _ h
      · exact li_single_minor 3 1 2 (by decide) (by decide) _ _ h
  · rw [hr0, hr1, hr2, hr3, det_flat_shape]
    intro h
    apply mul_ne_zero hX hY
    linear_combination h
  · change ![r0, r1, r2, r3] c ⬝ᵥ A i (σ i c) = 0
    fin_cases i <;> fin_cases c
    · change r0 ⬝ᵥ A 0 (σ 0 0) = 0
      rw [he]; exact R0.1
    · change r1 ⬝ᵥ A 0 (σ 0 1) = 0
      rw [he]; exact R1.1
    · change r2 ⬝ᵥ A 0 (σ 0 2) = 0
      rw [he]; exact R2.1
    · change r3 ⬝ᵥ A 0 (σ 0 3) = 0
      rw [he]; exact R3.1
    · exact R0.2.1
    · exact R1.2.1
    · exact R2.2.1
    · exact R3.2.1
    · exact R0.2.2
    · exact R1.2.2
    · exact R2.2.2
    · exact R3.2.2

end RotaBinary
