import RotaBinary.ColumnCoord

/-!
# Rooted forests of column normals

A **rooted forest** on the coordinates is a parent map `p` with values in `Option` (the value
`none` is the root) that strictly lowers a rank. Its edge vectors `edgeVec (some x) (p x)`, that is
`e_x + e_(p x)` with `e_none = 0`, are linearly independent
(`linearIndependent_edgeVec_parent`): in a vanishing combination the coordinate `x` reads the
coefficient of `x` plus the coefficients of its children, which have larger rank.

A placement whose columns are independent and lie in the kernels of the edge vectors of a rooted
forest, one vertex per column, has independent column normals
(`linearIndependent_columnNormal_of_forest`). The edge vector `e_x + e_(p x)` kills a vector `v`
exactly when `v` takes one value at both ends of the edge (with the value `0` at the root).

## decide sites

None.
-/

set_option autoImplicit false

namespace RotaBinary

open Matrix Finset

variable {n : ℕ}

/-- Coordinate `j` of a combination of the edge vectors of a parent map: the coefficient of `j`
plus the coefficients of the children of `j`. -/
theorem sum_smul_edgeVec_parent_apply (p : Fin (n + 1) → Option (Fin (n + 1)))
    (g : Fin (n + 1) → ZMod 2) (j : Fin (n + 1)) :
    (∑ x, g x • edgeVec (some x) (p x)) j =
      g j + ∑ x, g x * (if p x = some j then 1 else 0) := by
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, edgeVec, mul_add,
    Finset.sum_add_distrib, Option.some.injEq, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]

/-- **Rooted forest.** The edge vectors of a parent map that strictly lowers a rank are linearly
independent. -/
theorem linearIndependent_edgeVec_parent (p : Fin (n + 1) → Option (Fin (n + 1)))
    (h : Fin (n + 1) → ℕ) (hp : ∀ x y, p x = some y → h y < h x) :
    LinearIndependent (ZMod 2) fun x => edgeVec (some x) (p x) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hg
  set M := Finset.univ.sup h with hM
  have hle : ∀ x, h x ≤ M := fun x => Finset.le_sup (Finset.mem_univ x)
  have key : ∀ d, ∀ x, M - h x = d → g x = 0 := by
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      intro x hx
      have hsum : ∑ y, g y * (if p y = some x then 1 else 0) = 0 := by
        refine Finset.sum_eq_zero fun y _ => ?_
        by_cases hy : p y = some x
        · have hlt := hp y x hy
          have hy' := hle y
          rw [ih (M - h y) (by omega) y rfl, zero_mul]
        · rw [if_neg hy, mul_zero]
      have hx0 := sum_smul_edgeVec_parent_apply p g x
      rw [hg, hsum, add_zero] at hx0
      exact hx0.symm
  exact fun x => key _ x rfl

/-- The matrix of the edge vectors of a rooted forest, listed along a bijection, is invertible. -/
theorem det_edgeVec_parent_ne_zero (p : Fin (n + 1) → Option (Fin (n + 1)))
    (h : Fin (n + 1) → ℕ) (hp : ∀ x y, p x = some y → h y < h x)
    (τ : Equiv.Perm (Fin (n + 1))) :
    (Matrix.of fun c => edgeVec (some (τ c)) (p (τ c))).det ≠ 0 := by
  rw [← linearIndependent_iff_det_ne_zero]
  exact (linearIndependent_edgeVec_parent p h hp).comp τ τ.injective

/-- **Forest placement.** Independent columns, column `c` in the kernel of the edge vector of the
vertex `τ c` of a rooted forest: the column normals are independent. -/
theorem linearIndependent_columnNormal_of_forest
    (A : Fin n → Fin (n + 1) → Fin (n + 1) → ZMod 2) (σ : Fin n → Equiv.Perm (Fin (n + 1)))
    (p : Fin (n + 1) → Option (Fin (n + 1))) (h : Fin (n + 1) → ℕ)
    (hp : ∀ x y, p x = some y → h y < h x) (τ : Equiv.Perm (Fin (n + 1)))
    (hind : ∀ c, LinearIndependent (ZMod 2) fun i => A i (σ i c))
    (horth : ∀ i c, ∑ j, edgeVec (some (τ c)) (p (τ c)) j * A i (σ i c) j = 0) :
    LinearIndependent (ZMod 2) (columnNormal A σ) := by
  rw [linearIndependent_columnNormal_iff_coord]
  refine ⟨hind, Matrix.of fun c => edgeVec (some (τ c)) (p (τ c)),
    det_edgeVec_parent_ne_zero p h hp τ, fun i c => ?_⟩
  simp only [mulVec, dotProduct, of_apply]
  exact horth i c

end RotaBinary
