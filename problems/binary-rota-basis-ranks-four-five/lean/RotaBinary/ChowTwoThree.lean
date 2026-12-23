import RotaBinary.ChowWitness

/-!
# Chow's `C(2)` fails at rank three over the field with two elements

Chow (Reduction of Rota's basis conjecture to a problem on three bases, SIAM J. Discrete Math. 23
(2009) 369-371, p. 370): "C(2) is false.... take M(K4), the graphic matroid of the complete graph
on four vertices, and let the Ii be the three pairs of nonincident edges of K4."

`not_chowAt_two_three : ¬ ChowAt 2 3` is this counterexample in the kernel. `M(K₄)` is represented
over `𝔽₂` by the six nonzero vectors of `𝔽₂³` other than `e₂`; the three pairs of nonincident edges
are the rows `{x, x + e₂}`. The proof is a parity certificate, not a listing of grids: the first two
coordinates are constant on each row and sum to zero over the three rows, so every column (one
element of each row) has a sum in `{0, e₂}`; the two column sums add up to the sum of all six
vectors, whose last coordinate is `1`; hence one column sums to `0` and is dependent.

Fixed certificate: the facts about the one fixed instance (card of the classes and rows,
the determinant of two fixed `3 × 3` matrices, coordinates of the six labels) are checked by `rfl`,
`simp` and `fin_cases` on that instance; no `decide`, nothing ranges over a growing family.
-/

set_option autoImplicit false

namespace RotaBinary

open Finset

/-- The six labels of `M(K₄)` over `𝔽₂`, indexed by (basis, position): basis `0` is
`e₀, e₀ + e₂, e₁`, basis `1` is `e₁ + e₂, e₀ + e₁, e₀ + e₁ + e₂`. -/
def k4Vec (x : Fin 2 × Fin 3) : Fin 3 → ZMod 2 :=
  ![![![1, 0, 0], ![1, 0, 1], ![0, 1, 0]], ![![0, 1, 1], ![1, 1, 0], ![1, 1, 1]]] x.1 x.2

/-- The prescribed row of each label: the three pairs `{x, x + e₂}` (the pairs of nonincident
edges of `K₄`). -/
def k4Row (x : Fin 2 × Fin 3) : Fin 3 :=
  ![![0, 0, 1], ![1, 2, 2]] x.1 x.2

/-- Two nonzero distinct vectors over `𝔽₂` are linearly independent (any dimension). -/
theorem linearIndepOn_pair_zmod_two' {E : Type} {m : ℕ} (φ : E → Fin m → ZMod 2) {u w : E}
    (huw : u ≠ w) (hu : φ u ≠ 0) (hw : φ w ≠ 0) (hne : φ u ≠ φ w) :
    LinearIndepOn (ZMod 2) φ {u, w} := by
  rw [linearIndepOn_pair_iff φ huw hu]
  intro c
  rcases eq_or_ne c 0 with rfl | hc
  · rw [zero_smul]
    exact fun h => hw h.symm
  · rw [zmod_two_eq_one_of_ne_zero c hc, one_smul]
    exact hne

/-- The two bases of the instance are independent (determinant of a fixed `3 × 3` matrix). -/
theorem k4_basis_indep (l : Fin 2) : LinearIndepOn (ZMod 2) k4Vec {x | x.1 = l} := by
  have hset : {x : Fin 2 × Fin 3 | x.1 = l} = Set.range (Prod.mk l) := by
    ext x
    constructor
    · intro hx
      exact ⟨x.2, Prod.ext hx.symm rfl⟩
    · rintro ⟨i, rfl⟩
      rfl
  rw [hset, linearIndepOn_range_iff (Prod.mk_right_injective l)]
  have := (linearIndependent_iff_det_ne_zero (Matrix.of fun i => k4Vec (l, i))).2
  refine this ?_
  fin_cases l <;> simp [Matrix.det_fin_three, k4Vec]

theorem k4_row_sub (r : Fin 3) :
    {x : Fin 2 × Fin 3 | some (k4Row x) = some r} ⊆
      {(![(0 : Fin 2), 0, 1] r, ![(0 : Fin 3), 2, 1] r), (![(0 : Fin 2), 1, 1] r,
        ![(1 : Fin 3), 0, 2] r)} := by
  intro x hx
  simp only [Set.mem_ofPred_eq, Option.some.injEq] at hx
  subst hx
  rcases x with ⟨l, i⟩
  fin_cases l <;> fin_cases i <;> simp [k4Row]

/-- **Chow's counterexample**: `C(2)` fails for `M(K₄)`, a binary matroid of rank three. -/
theorem not_chowAt_two_three : ¬ ChowAt 2 3 := by
  intro h
  have hβ : ∀ l : Fin 2, #{x : Fin 2 × Fin 3 | x.1 = l} = 3 ∧
      LinearIndepOn (ZMod 2) k4Vec {x | x.1 = l} := fun l =>
    ⟨by fin_cases l <;> rfl, k4_basis_indep l⟩
  have hrowc : ∀ r : Fin 3, #{x : Fin 2 × Fin 3 | some (k4Row x) = some r} ≤ 2 := by
    intro r
    fin_cases r <;> exact le_of_eq rfl
  have hrowi : ∀ r : Fin 3,
      LinearIndepOn (ZMod 2) k4Vec {x : Fin 2 × Fin 3 | some (k4Row x) = some r} := by
    intro r
    refine LinearIndepOn.mono ?_ (k4_row_sub r)
    fin_cases r <;>
      refine linearIndepOn_pair_zmod_two' k4Vec (by simp) ?_ ?_ ?_ <;>
      · intro hv
        have h0 := congrFun hv 0
        have h1 := congrFun hv 1
        have h2 := congrFun hv 2
        simp [k4Vec] at h0 h1 h2
  obtain ⟨R, C, hR, hbij, hcol⟩ := h (Fin 2 × Fin 3) (Fin 2) (by simp) k4Vec Prod.fst hβ
    (fun x => some (k4Row x)) hrowc hrowi
  have hRρ : ∀ x, R x = k4Row x := fun x => hR x _ rfl
  -- a column meets every row once
  have hsum : ∀ (l : Fin 2) (g : Fin 3 → ZMod 2),
      ∑ x ∈ ({x | C x = l} : Finset (Fin 2 × Fin 3)), g (R x) = ∑ r, g r := by
    intro l g
    have := hbij.sum_comp (fun y : Fin 3 × Fin 2 => if y.2 = l then g y.1 else 0)
    rw [Finset.sum_filter]
    simp only at this
    rw [this, Fintype.sum_prod_type]
    simp
  -- the first two coordinates depend only on the row
  have hc0 : ∀ x, k4Vec x 0 = ![1, 0, 1] (k4Row x) := by
    rintro ⟨l, i⟩
    fin_cases l <;> fin_cases i <;> rfl
  have hc1 : ∀ x, k4Vec x 1 = ![0, 1, 1] (k4Row x) := by
    rintro ⟨l, i⟩
    fin_cases l <;> fin_cases i <;> rfl
  set S : Fin 2 → Fin 3 → ZMod 2 := fun l =>
    ∑ x ∈ ({x | C x = l} : Finset (Fin 2 × Fin 3)), k4Vec x with hS
  have hS0 : ∀ l, S l 0 = 0 := by
    intro l
    simp only [hS, Finset.sum_apply, hc0, ← hRρ]
    rw [hsum l (![1, 0, 1] : Fin 3 → ZMod 2)]
    rfl
  have hS1 : ∀ l, S l 1 = 0 := by
    intro l
    simp only [hS, Finset.sum_apply, hc1, ← hRρ]
    rw [hsum l (![0, 1, 1] : Fin 3 → ZMod 2)]
    rfl
  -- the two column sums add up to the sum of all six labels; its last coordinate is `1`
  have htot : S 0 2 + S 1 2 = 1 := by
    have hfib := Finset.sum_fiberwise (s := (univ : Finset (Fin 2 × Fin 3))) (g := C)
      (f := fun x => k4Vec x 2)
    simp only [hS, Finset.sum_apply]
    rw [Fin.sum_univ_two] at hfib
    rw [hfib]
    rfl
  obtain ⟨l, hl⟩ : ∃ l, S l 2 = 0 := by
    rcases eq_or_ne (S 0 2) 0 with h0 | h0
    · exact ⟨0, h0⟩
    · refine ⟨1, ?_⟩
      rw [zmod_two_eq_one_of_ne_zero _ h0] at htot
      linear_combination htot
  have hSl : S l = 0 := by
    funext j
    fin_cases j
    · exact hS0 l
    · exact hS1 l
    · exact hl
  -- the column `l` is nonempty and sums to zero: it is dependent
  obtain ⟨x0, hx0⟩ := hbij.2 (0, l)
  have hcolF : LinearIndepOn (ZMod 2) k4Vec
      (({x | C x = l} : Finset (Fin 2 × Fin 3)) : Set (Fin 2 × Fin 3)) := by
    convert hcol l using 1
    ext x
    simp
  have := linearIndepOn_finset_iff.1 hcolF (fun _ => 1) (by simpa [hS] using hSl) x0
    (by simpa using congrArg Prod.snd hx0)
  exact one_ne_zero this

end RotaBinary
