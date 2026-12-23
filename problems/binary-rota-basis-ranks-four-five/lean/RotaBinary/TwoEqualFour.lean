import RotaBinary.RankThree

/-!
# Property `R2` in dimension four on the stratum of two equal bases

`r2'_three_of_eq`: three labelled bases `A 0, A 1, A 2` of `𝔽₂⁴` with `A 1 = A 0` admit a
placement whose column normals are linearly independent (the conclusion of `R2' 3` on this
stratum; every last basis then completes the grid, `exists_matching_of_normals`).

Certificate (uniform, no listing of frames or placements):

* The frame is moved to coordinates (`A 0 = A 1 = e`, third row `m`) by
  `linearIndependent_columnNormal_of_mulVec`;
* The coordinate rows are placed by the identity and by the involution `(0 1)(2 3)`
  (`pairPerm`): columns `0, 1` hold `e 0, e 1`, columns `2, 3` hold `e 2, e 3`, so the normals of
  columns `0, 1` live on the coordinates `{2, 3}` and those of columns `2, 3` on `{0, 1}`;
* `eqFrame_good`: if the two vectors of `m` placed in columns `0, 1` have independent
  `{2, 3}`-parts and the two placed in columns `2, 3` have independent `{0, 1}`-parts, the normal
  matrix is block anti-diagonal with determinant `d23 * d01 ≠ 0`
  (`linearIndependent_columnNormal_iff_coord` with the explicit normal matrix);
* `exists_laplace_split`: such an ordering exists, by the Laplace expansion of `det m` along the
  column pairs `{0, 1}`, `{2, 3}` (`det_laplace_four`, a ring identity): a nonzero determinant has a
  nonzero Laplace term.
-/

set_option autoImplicit false

namespace RotaBinary

open Matrix Finset

/-- The `2 × 2` minor of two vectors on the coordinates `0, 1`. -/
def d01 {R : Type*} [CommRing R] (x y : Fin 4 → R) : R := x 0 * y 1 - x 1 * y 0

/-- The `2 × 2` minor of two vectors on the coordinates `2, 3`. -/
def d23 {R : Type*} [CommRing R] (x y : Fin 4 → R) : R := x 2 * y 3 - x 3 * y 2

/-- Laplace expansion of a `4 × 4` determinant along the column pairs `{0, 1}` and `{2, 3}`. -/
theorem det_laplace_four {R : Type*} [CommRing R] (m : Fin 4 → Fin 4 → R) :
    (Matrix.of m).det = d01 (m 0) (m 1) * d23 (m 2) (m 3) - d01 (m 0) (m 2) * d23 (m 1) (m 3) +
      d01 (m 0) (m 3) * d23 (m 1) (m 2) + d01 (m 1) (m 2) * d23 (m 0) (m 3) -
      d01 (m 1) (m 3) * d23 (m 0) (m 2) + d01 (m 2) (m 3) * d23 (m 0) (m 1) := by
  rw [det_succ_row_zero]
  simp [Fin.sum_univ_succ, det_fin_three, Fin.succAbove, d01, d23]
  ring

/-- The frame of `𝔽₂⁴` with two coordinate rows and a third row `m`. -/
def eqFrame (m : Fin 4 → Fin 4 → ZMod 2) : Fin 3 → Fin 4 → Fin 4 → ZMod 2 :=
  ![fun k => Pi.single k 1, fun k => Pi.single k 1, m]

/-- The fixed-point-free involution `(0 1)(2 3)` placing the second coordinate row. -/
def pairPerm : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 2 3

/-- Two coordinate vectors and a vector with a nonzero third coordinate are independent. -/
theorem li_single_single (p q r : Fin 4) (hpq : p ≠ q) (hrp : r ≠ p) (hrq : r ≠ q)
    (x : Fin 4 → ZMod 2) (hx : x r ≠ 0) :
    LinearIndependent (ZMod 2) ![(Pi.single p 1 : Fin 4 → ZMod 2), Pi.single q 1, x] := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hr : c 2 * x r = 0 := by
    simpa [Fin.sum_univ_three, hrp, hrq] using congrFun hc r
  have hp : c 0 + c 2 * x p = 0 := by
    simpa [Fin.sum_univ_three, hpq] using congrFun hc p
  have hq : c 1 + c 2 * x q = 0 := by
    simpa [Fin.sum_univ_three, hpq.symm] using congrFun hc q
  have h2 : c 2 = 0 := (mul_eq_zero.1 hr).resolve_right hx
  rw [h2, zero_mul, add_zero] at hp hq
  intro i
  fin_cases i
  · exact hp
  · exact hq
  · exact h2

theorem eqFrame_good (m : Fin 4 → Fin 4 → ZMod 2) (ρ : Equiv.Perm (Fin 4))
    (h1 : d23 (m (ρ 0)) (m (ρ 1)) ≠ 0) (h2 : d01 (m (ρ 2)) (m (ρ 3)) ≠ 0) :
    LinearIndependent (ZMod 2) (columnNormal (eqFrame m) ![1, pairPerm, ρ]) := by
  set x := m (ρ 0) with hx
  set y := m (ρ 1) with hy
  set z := m (ρ 2) with hz
  set w := m (ρ 3) with hw
  have hx' : x 2 ≠ 0 ∨ x 3 ≠ 0 := by
    by_contra h
    push Not at h
    exact h1 (by simp [d23, h.1, h.2])
  have hy' : y 2 ≠ 0 ∨ y 3 ≠ 0 := by
    by_contra h
    push Not at h
    exact h1 (by simp [d23, h.1, h.2])
  have hz' : z 0 ≠ 0 ∨ z 1 ≠ 0 := by
    by_contra h
    push Not at h
    exact h2 (by simp [d01, h.1, h.2])
  have hw' : w 0 ≠ 0 ∨ w 1 ≠ 0 := by
    by_contra h
    push Not at h
    exact h2 (by simp [d01, h.1, h.2])
  have hc0 : (fun i => eqFrame m i ((![1, pairPerm, ρ] : Fin 3 → Equiv.Perm (Fin 4)) i 0)) =
      ![Pi.single 0 1, Pi.single 1 1, x] := by
    funext i
    fin_cases i <;> rfl
  have hc1 : (fun i => eqFrame m i ((![1, pairPerm, ρ] : Fin 3 → Equiv.Perm (Fin 4)) i 1)) =
      ![Pi.single 1 1, Pi.single 0 1, y] := by
    funext i
    fin_cases i <;> rfl
  have hc2 : (fun i => eqFrame m i ((![1, pairPerm, ρ] : Fin 3 → Equiv.Perm (Fin 4)) i 2)) =
      ![Pi.single 2 1, Pi.single 3 1, z] := by
    funext i
    fin_cases i <;> rfl
  have hc3 : (fun i => eqFrame m i ((![1, pairPerm, ρ] : Fin 3 → Equiv.Perm (Fin 4)) i 3)) =
      ![Pi.single 3 1, Pi.single 2 1, w] := by
    funext i
    fin_cases i <;> rfl
  rw [linearIndependent_columnNormal_iff_coord]
  refine ⟨fun c => ?_, !![0, 0, x 3, x 2; 0, 0, y 3, y 2; z 1, z 0, 0, 0; w 1, w 0, 0, 0], ?_,
    fun i c => ?_⟩
  · fin_cases c
    · change LinearIndependent (ZMod 2) (fun i => eqFrame m i
        ((![1, pairPerm, ρ] : Fin 3 → Equiv.Perm (Fin 4)) i 0))
      rw [hc0]
      rcases hx' with h | h
      · exact li_single_single 0 1 2 (by simp) (by simp) (by simp) _ h
      · exact li_single_single 0 1 3 (by simp) (by simp) (by simp) _ h
    · change LinearIndependent (ZMod 2) (fun i => eqFrame m i
        ((![1, pairPerm, ρ] : Fin 3 → Equiv.Perm (Fin 4)) i 1))
      rw [hc1]
      rcases hy' with h | h
      · exact li_single_single 1 0 2 (by simp) (by simp) (by simp) _ h
      · exact li_single_single 1 0 3 (by simp) (by simp) (by simp) _ h
    · change LinearIndependent (ZMod 2) (fun i => eqFrame m i
        ((![1, pairPerm, ρ] : Fin 3 → Equiv.Perm (Fin 4)) i 2))
      rw [hc2]
      rcases hz' with h | h
      · exact li_single_single 2 3 0 (by simp) (by simp) (by simp) _ h
      · exact li_single_single 2 3 1 (by simp) (by simp) (by simp) _ h
    · change LinearIndependent (ZMod 2) (fun i => eqFrame m i
        ((![1, pairPerm, ρ] : Fin 3 → Equiv.Perm (Fin 4)) i 3))
      rw [hc3]
      rcases hw' with h | h
      · exact li_single_single 3 2 0 (by simp) (by simp) (by simp) _ h
      · exact li_single_single 3 2 1 (by simp) (by simp) (by simp) _ h
  · have hg : (!![0, 0, x 3, x 2; 0, 0, y 3, y 2; z 1, z 0, 0, 0; w 1, w 0, 0, 0] :
        Matrix (Fin 4) (Fin 4) (ZMod 2)).det = d23 x y * d01 z w := by
      rw [det_laplace_four]
      simp [d01, d23]
      ring
    rw [hg]
    exact mul_ne_zero h1 h2
  · fin_cases i <;> fin_cases c <;>
      simp [mulVec, dotProduct, Fin.sum_univ_four, eqFrame, pairPerm, Equiv.swap_apply_def,
        Pi.single_apply, hx, hy, hz, hw] <;> ring_nf <;> reduce_mod_char

/-- **Laplace choice.** For a basis `m` of `𝔽₂⁴` some ordering `ρ` puts two vectors with
independent `{2, 3}`-parts first and two vectors with independent `{0, 1}`-parts last. -/
theorem exists_laplace_split (m : Fin 4 → Fin 4 → ZMod 2) (hm : (Matrix.of m).det ≠ 0) :
    ∃ ρ : Equiv.Perm (Fin 4), d23 (m (ρ 0)) (m (ρ 1)) ≠ 0 ∧ d01 (m (ρ 2)) (m (ρ 3)) ≠ 0 := by
  by_contra H
  push Not at H
  have key : ∀ ρ : Equiv.Perm (Fin 4), d23 (m (ρ 0)) (m (ρ 1)) * d01 (m (ρ 2)) (m (ρ 3)) = 0 := by
    intro ρ
    by_cases h : d23 (m (ρ 0)) (m (ρ 1)) = 0
    · rw [h, zero_mul]
    · rw [H ρ h, mul_zero]
  have k1 : d23 (m 0) (m 1) * d01 (m 2) (m 3) = 0 := key 1
  have k2 : d23 (m 0) (m 2) * d01 (m 1) (m 3) = 0 := by
    simpa [Equiv.swap_apply_def] using key (Equiv.swap 1 2)
  have k3 : d23 (m 0) (m 3) * d01 (m 2) (m 1) = 0 := by
    simpa [Equiv.swap_apply_def] using key (Equiv.swap 1 3)
  have k4 : d23 (m 2) (m 1) * d01 (m 0) (m 3) = 0 := by
    simpa [Equiv.swap_apply_def] using key (Equiv.swap 0 2)
  have k5 : d23 (m 3) (m 1) * d01 (m 2) (m 0) = 0 := by
    simpa [Equiv.swap_apply_def] using key (Equiv.swap 0 3)
  have k6 : d23 (m 2) (m 3) * d01 (m 0) (m 1) = 0 := by
    simpa [Equiv.swap_apply_def] using key ((Equiv.swap 0 2).trans (Equiv.swap 1 3))
  apply hm
  rw [det_laplace_four]
  simp only [d01, d23] at k1 k2 k3 k4 k5 k6 ⊢
  linear_combination k6 - k5 - k4 - k3 - k2 + k1

/-- **Property `R2` in dimension four on the stratum of two equal bases**: if two of the three
labelled bases of `𝔽₂⁴` coincide (`A 1 = A 0`), a placement with linearly independent column normals
exists. -/
theorem r2'_three_of_eq (A : Fin 3 → Fin (3 + 1) → Fin (3 + 1) → ZMod 2)
    (hA : ∀ i, LinearIndependent (ZMod 2) (A i)) (h10 : A 1 = A 0) :
    ∃ σ : Fin 3 → Equiv.Perm (Fin (3 + 1)), LinearIndependent (ZMod 2) (columnNormal A σ) := by
  have hdet0 : (colMat (A 0)).det ≠ 0 := det_colMat_ne_zero (hA 0)
  let P := (colMat (A 0))⁻¹
  have hPdet : P.det ≠ 0 :=
    (isUnit_nonsing_inv_det _ (isUnit_iff_ne_zero.2 hdet0)).ne_zero
  have hstd : ∀ k, P *ᵥ A 0 k = Pi.single k 1 := fun k => by
    rw [← colMat_mulVec_single (A 0) k, mulVec_mulVec,
      nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hdet0), one_mulVec]
  let m : Fin 4 → Fin 4 → ZMod 2 := fun k => P *ᵥ A 2 k
  have hm : (Matrix.of m).det ≠ 0 := by
    have h1 : (colMat m).det ≠ 0 := by
      rw [colMat_mulVec_left, det_mul]
      exact mul_ne_zero hPdet (det_colMat_ne_zero (hA 2))
    rwa [colMat, ← det_transpose] at h1
  have hframe : (fun i k => P *ᵥ A i k) = eqFrame m := by
    funext i k
    fin_cases i
    · simp [eqFrame, hstd]
    · simp [eqFrame, h10, hstd]
    · rfl
  obtain ⟨ρ, h1, h2⟩ := exists_laplace_split m hm
  exact ⟨![1, pairPerm, ρ], linearIndependent_columnNormal_of_mulVec A _ P hPdet
    (by rw [hframe]; exact eqFrame_good m ρ h1 h2)⟩

/-- Satisfiability of the stratum hypotheses of `r2'_three_of_eq`: the coordinate basis three
times. -/
theorem twoEqualFour_witness :
    ∃ A : Fin 3 → Fin (3 + 1) → Fin (3 + 1) → ZMod 2,
      (∀ i, LinearIndependent (ZMod 2) (A i)) ∧ A 1 = A 0 := by
  refine ⟨fun _ k => Pi.single k 1, fun _ => ?_, rfl⟩
  convert (Pi.basisFun (ZMod 2) (Fin (3 + 1))).linearIndependent using 1
  funext k
  simp

end RotaBinary
