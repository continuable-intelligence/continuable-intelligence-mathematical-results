import BorderedHornSix.ConvexCone

/-!
# The copositive borders and their decomposition

Write `P` for the polyhedron of borders `b` with `-1 ≤ bⱼ` and `0 ≤ bⱼ + bⱼ₊₂` for every `j`
(indices mod 5; the pairs `{j, j + 2}` are the entries `-1` of `horn`).

* **Necessity** (`nec`): if `[[H, b], [bᵀ, 1]]` is copositive then `b ∈ P`. The test vector `e₀ +
  e₅` gives `2 + 2b₀ ≥ 0`; the Horn zero `e₀ + e₂` lifted to `e₀ + e₂ + τ e₅` gives
  `2τ (b₀ + b₂) + τ² ≥ 0`, which fails at `τ = -(b₀ + b₂)` when `b₀ + b₂ < 0`. The other indices
  follow by rotation (`borderedHorn_rot_mem_copositive`).
* **Rotations of `M_v`** (`vtx_rot_mem`): for every rotation `v` of the border `vtx`, `M_v` lies in
  `K_6^{(1)}`, by the rotation invariance of `K_6^{(1)}` from the one certificate of `Vertex.lean`.
* **Decomposition** (`borderedHorn_decomp`, `dec_min_zero`): if `b ∈ P` and `b₀` is a least entry,
  put `s = max 0 (-b₀)`, `t = max 0 (-b₁)`, `u = max 0 (-b₄)`. Then
  `M_b = (1 - s) M_0 + ((s + t - u)/2) M_{v'} + ((s - t + u)/2) M_{vtx} + N(d)`, where
  `v' = (-1, -1, 1, 1, 1)` is the rotation of `vtx` with `-1` at `0, 1`, `N(d)` is the border
  matrix of `d = (b₀ + s, b₁ + t - u, b₂ - s, b₃ - s, b₄ - t + u)`, and all coefficients and all
  entries of `d` are nonnegative (the minimality of `b₀` and the inequalities of `P`). So every
  border of `P`, after a rotation, lies in `conv{0, rotations of vtx} + ℝ⁵₊`, by a closed formula
  with no case split.
-/

set_option autoImplicit false

namespace BorderedHornSix

open MvPolynomial Matrix

/-! ### Necessity: copositive borders lie in `P` -/

theorem nec_zero {b : Fin 5 → ℝ} (h : borderedHorn b ∈ copositive 6) :
    -1 ≤ b 0 ∧ 0 ≤ b 0 + b 2 := by
  constructor
  · have hx := h.2 ![1, 0, 0, 0, 0, 1] (by intro i; fin_cases i <;> simp)
    simp [borderedHorn, dotProduct, mulVec, Fin.sum_univ_six] at hx
    linarith
  · by_contra hneg
    have hneg := not_le.mp hneg
    have hx := h.2 ![1, 0, 1, 0, 0, -(b 0 + b 2)] (by intro i; fin_cases i <;> simp; linarith)
    simp [borderedHorn, dotProduct, mulVec, Fin.sum_univ_six] at hx
    nlinarith

/-- NEC: a copositive border satisfies `-1 ≤ bⱼ` and `0 ≤ bⱼ + bⱼ₊₂` for every `j`. -/
theorem nec {b : Fin 5 → ℝ} (h : borderedHorn b ∈ copositive 6) (j : Fin 5) :
    -1 ≤ b j ∧ 0 ≤ b j + b (j + 2) := by
  have h' := nec_zero (borderedHorn_rot_mem_copositive j h)
  simp only [zero_add] at h'
  rwa [add_comm 2 j] at h'

/-! ### The five rotations of the border `vtx` -/

/-- For every rotation `v` of the border `vtx`, `M_v` lies in `K_6^{(1)}`. -/
theorem vtx_rot_mem (k : Fin 5) : borderedHorn (fun j => vtx (j + k)) ∈ parrilo 6 1 :=
  borderedHorn_rot_mem_parrilo k borderedHorn_vtx_mem

/-! ### The decomposition -/

/-- The matrix with border `d` and zeros elsewhere. -/
def borderPart (d : Fin 5 → ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  !![  0,   0,   0,   0,   0, d 0;
       0,   0,   0,   0,   0, d 1;
       0,   0,   0,   0,   0, d 2;
       0,   0,   0,   0,   0, d 3;
       0,   0,   0,   0,   0, d 4;
     d 0, d 1, d 2, d 3, d 4,   0]

theorem borderPart_mem {d : Fin 5 → ℝ} (hd : ∀ i, 0 ≤ d i) : borderPart d ∈ parrilo 6 1 := by
  refine nonneg_mem_parrilo_one ?_ fun i j => ?_
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [borderPart]
  · fin_cases i <;> fin_cases j <;> simp [borderPart, hd]

/-- The affine identity behind DEC, for all real `s, t, u` (checked entry by entry on the fixed
`6 × 6` table). -/
theorem borderedHorn_decomp (b : Fin 5 → ℝ) (s t u : ℝ) :
    borderedHorn b = (1 - s) • borderedHorn 0 +
      ((s + t - u) / 2) • borderedHorn (fun j => vtx (j + 4)) +
      ((s - t + u) / 2) • borderedHorn vtx +
      borderPart ![b 0 + s, b 1 + t - u, b 2 - s, b 3 - s, b 4 - t + u] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [borderedHorn, borderPart, vtx] <;> ring

/-- DEC at a border whose least entry is `b₀`. -/
theorem dec_min_zero {b : Fin 5 → ℝ} (h1 : ∀ j, -1 ≤ b j) (h2 : ∀ j, 0 ≤ b j + b (j + 2))
    (hmin : ∀ j, b 0 ≤ b j) : borderedHorn b ∈ parrilo 6 1 := by
  have h02 := h2 0
  have h30 := h2 3
  have h41 := h2 4
  simp only [Fin.reduceAdd, zero_add] at h02 h30 h41
  have m1 := hmin 1
  have m2 := hmin 2
  have m3 := hmin 3
  have m4 := hmin 4
  have h10 := h1 0
  set s := max 0 (-b 0) with hs
  set t := max 0 (-b 1) with ht
  set u := max 0 (-b 4) with hu
  have s0 : 0 ≤ s := le_max_left _ _
  have s1 : -b 0 ≤ s := le_max_right _ _
  have t0 : 0 ≤ t := le_max_left _ _
  have t1 : -b 1 ≤ t := le_max_right _ _
  have u0 : 0 ≤ u := le_max_left _ _
  have u1 : -b 4 ≤ u := le_max_right _ _
  have sle : s ≤ 1 := max_le (by norm_num) (by linarith)
  have tle : t ≤ s := max_le s0 (by linarith)
  have ule : u ≤ s := max_le s0 (by linarith)
  have d1 : u ≤ b 1 + t := max_le (by linarith) (by linarith)
  have d4 : t ≤ b 4 + u := max_le (by linarith) (by linarith)
  have d2 : s ≤ b 2 := max_le (by linarith) (by linarith)
  have d3 : s ≤ b 3 := max_le (by linarith) (by linarith)
  rw [borderedHorn_decomp b s t u]
  refine parrilo_add (parrilo_add (parrilo_add ?_ ?_) ?_) (borderPart_mem fun i => ?_)
  · exact parrilo_smul (by linarith) borderedHorn_zero_mem
  · exact parrilo_smul (by linarith) (vtx_rot_mem 4)
  · exact parrilo_smul (by linarith) borderedHorn_vtx_mem
  · fin_cases i <;> simp <;> linarith

end BorderedHornSix
