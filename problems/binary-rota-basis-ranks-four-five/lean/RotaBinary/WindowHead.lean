import RotaBinary.WindowCut

/-!
# Window designs from a head

The cut law `windowAt_of_cut` (`WindowCut.lean`) asks for eight local conditions on
`(ω, f, f')` at `c0 = 0`. Here the two orders come from two Leibniz terms. The head fixes the
vectors `u a0, u a1` of columns `0, 1` and `v b0, v b1, v b2` of columns `0, 1, 2`, with the
conditions of the cut law on columns `0, 1` and `v b2` equal to `1` at `ω 2` and `0` at `ω 3`.
A nonzero Leibniz term of `headY` (the indicators of `b0, b1, b2` and the coordinate rows
`ω 3, ω 4` of `v`) places the other two vectors of `v` with `y₃ (ω 3) = 1`, `y₄ (ω 4) = 1`.
The conditions of columns `2, 3, 4` on the `u`-side are then the coordinate rows
`ω 3, ω 4 + β ω 3, ω 0 + γ ω 4` of `u`, two row additions of `headX` (the indicators of
`a0, a1` and the coordinate rows `ω 3, ω 4, ω 0` of `u`), so they have its determinant, and a
nonzero Leibniz term places the other three vectors of `u` (`windowAt_of_head`).

## decide sites

Inequalities of fixed elements of `Fin 5`; on the fixed pair `cutU, cutV` with the fixed head:
the products with the two left inverses (`cut_headX`, `cut_headY`) and the seven head
conditions (`exists_windowAt_cut_head`).
-/

set_option autoImplicit false

namespace RotaBinary

open Matrix

/-- An invertible matrix over `𝔽₂` has a permutation through ones. -/
theorem exists_perm_ones_of_det {ι : Type} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι (ZMod 2)} (hM : M.det ≠ 0) : ∃ σ : Equiv.Perm ι, ∀ i, M i (σ i) = 1 := by
  rw [Matrix.det_apply] at hM
  obtain ⟨π, -, hπ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hM
  have hπ1 : ∀ i, M (π i) i = 1 := by
    intro i
    refine zmod_two_eq_one_of_ne_zero _ fun h0 => hπ ?_
    rw [Units.smul_def]
    exact smul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ i) h0)
  refine ⟨π.symm, fun s => ?_⟩
  have h := hπ1 (π.symm s)
  rwa [Equiv.apply_symm_apply] at h

theorem eq_of_ite_eq_one {p : Prop} [Decidable p] (h : (if p then (1 : ZMod 2) else 0) = 1) :
    p := by
  by_contra hp
  rw [if_neg hp] at h
  exact zero_ne_one h

/-- The `u`-matrix of a head: the indicators of `a0, a1` and the coordinate rows
`ω 3, ω 4, ω 0` of `u`. -/
def headX (u : Matrix (Fin 5) (Fin 5) (ZMod 2)) (ω : Equiv.Perm (Fin 5)) (a0 a1 : Fin 5) :
    Matrix (Fin 5) (Fin 5) (ZMod 2) :=
  Matrix.of fun i j =>
    if i = 0 then (if j = a0 then 1 else 0) else if i = 1 then (if j = a1 then 1 else 0)
    else if i = 2 then u j (ω 3) else if i = 3 then u j (ω 4) else u j (ω 0)

/-- The `v`-matrix of a head: the indicators of `b0, b1, b2` and the coordinate rows `ω 3, ω 4`
of `v`. -/
def headY (v : Matrix (Fin 5) (Fin 5) (ZMod 2)) (ω : Equiv.Perm (Fin 5)) (b0 b1 b2 : Fin 5) :
    Matrix (Fin 5) (Fin 5) (ZMod 2) :=
  Matrix.of fun i j =>
    if i = 0 then (if j = b0 then 1 else 0) else if i = 1 then (if j = b1 then 1 else 0)
    else if i = 2 then (if j = b2 then 1 else 0) else if i = 3 then v j (ω 3) else v j (ω 4)

/-- **Head law.** A head meeting the cut conditions on its columns, with invertible `headX` and
`headY`, extends to a window design. -/
theorem windowAt_of_head {u v : Matrix (Fin 5) (Fin 5) (ZMod 2)} {ω : Equiv.Perm (Fin 5)}
    {a0 a1 b0 b1 b2 : Fin 5}
    (hx0 : u a0 (ω 2) = 0) (hy0 : v b0 (ω 2) = 0)
    (h0 : u a0 (ω 0) * v b0 (ω 1) + u a0 (ω 1) * v b0 (ω 0) = 1)
    (h1 : u a1 (ω 1) * v b1 (ω 2) + u a1 (ω 2) * v b1 (ω 1) = 1)
    (ha : u a1 (ω 2) * v b1 (ω 3) + u a1 (ω 3) * v b1 (ω 2) = 0)
    (hy2 : v b2 (ω 2) = 1) (hy2' : v b2 (ω 3) = 0)
    (hX : (headX u ω a0 a1).det ≠ 0) (hY : (headY v ω b0 b1 b2).det ≠ 0) :
    ∃ f f' : Equiv.Perm (Fin 5), WindowAt u v ω f f' := by
  obtain ⟨g, hg⟩ := exists_perm_ones_of_det hY
  have hg0 : g 0 = b0 := eq_of_ite_eq_one (hg 0 : (if g 0 = b0 then (1 : ZMod 2) else 0) = 1)
  have hg1 : g 1 = b1 := eq_of_ite_eq_one (hg 1 : (if g 1 = b1 then (1 : ZMod 2) else 0) = 1)
  have hg2 : g 2 = b2 := eq_of_ite_eq_one (hg 2 : (if g 2 = b2 then (1 : ZMod 2) else 0) = 1)
  have hg3 : v (g 3) (ω 3) = 1 := hg 3
  have hg4 : v (g 4) (ω 4) = 1 := hg 4
  have hN : Matrix.det (Matrix.updateRow ((headX u ω a0 a1).updateRow 4
      (headX u ω a0 a1 4 + v (g 4) (ω 0) • headX u ω a0 a1 3)) 3
        (((headX u ω a0 a1).updateRow 4 (headX u ω a0 a1 4 +
          v (g 4) (ω 0) • headX u ω a0 a1 3)) 3 + v (g 3) (ω 4) •
          ((headX u ω a0 a1).updateRow 4 (headX u ω a0 a1 4 +
            v (g 4) (ω 0) • headX u ω a0 a1 3)) 2)) ≠ 0 := by
    rw [Matrix.det_updateRow_add_smul_self _ (by decide : (3 : Fin 5) ≠ 2),
      Matrix.det_updateRow_add_smul_self _ (by decide : (4 : Fin 5) ≠ 3)]
    exact hX
  obtain ⟨f, hf⟩ := exists_perm_ones_of_det hN
  have hf0 : f 0 = a0 := eq_of_ite_eq_one (hf 0 : (if f 0 = a0 then (1 : ZMod 2) else 0) = 1)
  have hf1 : f 1 = a1 := eq_of_ite_eq_one (hf 1 : (if f 1 = a1 then (1 : ZMod 2) else 0) = 1)
  have hf2 : u (f 2) (ω 3) = 1 := hf 2
  have hf3 : u (f 3) (ω 4) + v (g 3) (ω 4) * u (f 3) (ω 3) = 1 := hf 3
  have hf4 : u (f 4) (ω 0) + v (g 4) (ω 0) * u (f 4) (ω 4) = 1 := hf 4
  refine ⟨f, g, windowAt_of_cut 0 ?_ ?_ ?_ ?_⟩
  · intro c
    fin_cases c
    · change u (f 0) (ω 0) * v (g 0) (ω 1) + u (f 0) (ω 1) * v (g 0) (ω 0) = 1
      rw [hf0, hg0]
      exact h0
    · change u (f 1) (ω 1) * v (g 1) (ω 2) + u (f 1) (ω 2) * v (g 1) (ω 1) = 1
      rw [hf1, hg1]
      exact h1
    · change u (f 2) (ω 2) * v (g 2) (ω 3) + u (f 2) (ω 3) * v (g 2) (ω 2) = 1
      rw [hg2, hy2', hy2, hf2]
      ring
    · change u (f 3) (ω 3) * v (g 3) (ω 4) + u (f 3) (ω 4) * v (g 3) (ω 3) = 1
      rw [hg3]
      linear_combination hf3
    · change u (f 4) (ω 4) * v (g 4) (ω 0) + u (f 4) (ω 0) * v (g 4) (ω 4) = 1
      rw [hg4]
      linear_combination hf4
  · rw [zero_add, hf0]
    exact hx0
  · rw [zero_add, hg0]
    exact hy0
  · simp only [zero_add]
    rw [hf1, hg1]
    exact ha

theorem cut_headX : (headX cutU (Equiv.addRight 4) 2 1).det ≠ 0 :=
  Matrix.det_ne_zero_of_left_inverse (B := !![1, 1, 1, 1, 1; 0, 1, 0, 0, 0; 1, 0, 0, 0, 0;
    0, 0, 1, 0, 1; 0, 0, 0, 1, 1]) (by decide)

theorem cut_headY : (headY cutV (Equiv.addRight 4) 4 0 2).det ≠ 0 :=
  Matrix.det_ne_zero_of_left_inverse (B := !![0, 1, 0, 0, 0; 1, 1, 1, 0, 1; 0, 0, 1, 0, 0;
    0, 0, 1, 1, 1; 1, 0, 0, 0, 0]) (by decide)

/-- The fixed pair meets the head law. -/
theorem exists_windowAt_cut_head :
    ∃ f f' : Equiv.Perm (Fin 5), WindowAt cutU cutV (Equiv.addRight 4) f f' :=
  windowAt_of_head (a0 := 2) (a1 := 1) (b0 := 4) (b1 := 0) (b2 := 2) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) cut_headX cut_headY

end RotaBinary
