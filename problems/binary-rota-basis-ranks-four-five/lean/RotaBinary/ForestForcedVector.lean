import RotaBinary.AllOnesPairPlaced

/-!
# Forest placements and two rows with one forced vector

A **forest placement** of a frame (`ForestPlaced`) has orders whose column normals are the edge
vectors of a rooted forest, one vertex per column; it places the frame
(`ForestPlaced.exists_columnNormal`, through `linearIndependent_columnNormal_of_forest`).

If a normal meets at most one vector of a row evenly, a column with that normal takes this vector
from every copy of the row, so two equal rows make the column dependent
(`not_linearIndependent_of_rows_eq_of_unique_fit`). Two instances bound forest placements:

* every rooted forest has a root `x` (`exists_parent_eq_none`), its column normal is `e_x`, and
  `J - e_x` is the only vector of `J - I` orthogonal to `e_x`: two rows `J - I` admit no forest
  placement (`not_forestPlaced_of_rows_complementBasis`);
* every vertex `z` has its own edge `z - p z`; when each edge at `z` meets exactly one vector of a
  basis evenly, two rows equal to that basis admit no forest placement
  (`not_forestPlaced_of_rows_eq_of_unique_fit`); the basis
  `P_0 = (J - e_0, e_0 + e_1, ..., e_0 + e_5)` is such a basis at `z = 0`
  (`pairStarBasis_unique_fit`).

So the frames `(e, e, J - I, J - I, uJ_0)` and `(e, e, J - I, P_0, P_0)` have no forest placement
(`complementTwice_not_forestPlaced`, `pairStarTwice_not_forestPlaced`), and the second refutes
the forest law on the class `(e, e, J - I, V, W)` with `V`, `W` not the coordinate basis and not
both `J - I` (`not_forall_forestPlaced_twoWindowFrame`). Both frames are placed: their normals
are tree edges on the coordinates, at most one root edge, and one vector of weight three
(`complementTwice_placed`, `pairStarTwice_placed`).

## decide sites

`pairStarBasis_unique_fit` (the basis `P_0` against the seven edges at `0`),
`pairStarBasisInv_spec` (a fixed inverse), `pairStarBasis_one_ne` (one fixed vector), and for each
of the two frames: the inverse laws of five fixed permutations, a fixed inverse of the normals, the
thirty entries against the fixed normals, fixed left inverses of the six columns; the inequalities
`(2 : Fin 5) ≠ 3`, `(3 : Fin 5) ≠ 4`.
-/

set_option autoImplicit false

namespace RotaBinary

open Matrix Finset

/-- A **forest placement** of a frame: orders `σ`, a rooted forest `p` with a rank `h` that the
parent lowers, and a bijection `τ` of the columns onto the vertices, with independent columns and
column `c` orthogonal to the edge vector of the vertex `τ c`. -/
def ForestPlaced {n : ℕ} (A : Fin n → Fin (n + 1) → Fin (n + 1) → ZMod 2) : Prop :=
  ∃ (σ : Fin n → Equiv.Perm (Fin (n + 1))) (p : Fin (n + 1) → Option (Fin (n + 1)))
    (h : Fin (n + 1) → ℕ) (τ : Equiv.Perm (Fin (n + 1))),
    (∀ x y, p x = some y → h y < h x) ∧
    (∀ c, LinearIndependent (ZMod 2) fun i => A i (σ i c)) ∧
    ∀ i c, ∑ j, edgeVec (some (τ c)) (p (τ c)) j * A i (σ i c) j = 0

/-- A forest placement places the frame. -/
theorem ForestPlaced.exists_columnNormal {n : ℕ}
    {A : Fin n → Fin (n + 1) → Fin (n + 1) → ZMod 2} (hA : ForestPlaced A) :
    ∃ σ : Fin n → Equiv.Perm (Fin (n + 1)), LinearIndependent (ZMod 2) (columnNormal A σ) := by
  obtain ⟨σ, p, h, τ, hp, hind, horth⟩ := hA
  exact ⟨σ, linearIndependent_columnNormal_of_forest A σ p h hp τ hind horth⟩

/-- **Forced vector.** If `g` meets at most one vector of the row `i` evenly and the row `i'`
equals the row `i`, a column orthogonal to `g` holds one vector twice. -/
theorem not_linearIndependent_of_rows_eq_of_unique_fit {n : ℕ}
    (A : Fin n → Fin (n + 1) → Fin (n + 1) → ZMod 2) (σ : Fin n → Equiv.Perm (Fin (n + 1)))
    (c : Fin (n + 1)) (g : Fin (n + 1) → ZMod 2) {i i' : Fin n} (hii : i ≠ i')
    (hrow : A i' = A i)
    (huniq : ∀ k k', ∑ j, g j * A i k j = 0 → ∑ j, g j * A i k' j = 0 → k = k')
    (hi : ∑ j, g j * A i (σ i c) j = 0) (hi' : ∑ j, g j * A i' (σ i' c) j = 0) :
    ¬ LinearIndependent (ZMod 2) fun i => A i (σ i c) := by
  intro hli
  rw [hrow] at hi'
  have hk := huniq _ _ hi hi'
  apply hii
  apply hli.injective
  change A i (σ i c) = A i' (σ i' c)
  rw [hrow, hk]

/-- A rooted forest has a root: a vertex of least rank has no parent. -/
theorem exists_parent_eq_none {n : ℕ} (p : Fin (n + 1) → Option (Fin (n + 1)))
    (h : Fin (n + 1) → ℕ) (hp : ∀ x y, p x = some y → h y < h x) : ∃ x, p x = none := by
  obtain ⟨x, -, hx⟩ := Finset.exists_min_image Finset.univ h Finset.univ_nonempty
  refine ⟨x, ?_⟩
  rcases hpx : p x with _ | y
  · rfl
  · exact absurd (hx y (Finset.mem_univ y)) (not_le.2 (hp x y hpx))

/-- The edge vector of the root edge at `x` reads the coordinate `x`. -/
theorem sum_edgeVec_root_mul {n : ℕ} (x : Fin (n + 1)) (v : Fin (n + 1) → ZMod 2) :
    ∑ j, edgeVec (some x) none j * v j = v x := by
  simp [edgeVec]

/-- The vector `J - e_k` vanishes only at `k`. -/
theorem eq_of_complementBasis_apply_eq_zero {N : ℕ} {k x : Fin N}
    (h : complementBasis k x = 0) : x = k := by
  by_contra hne
  simp [complementBasis, hne] at h

/-- **Two rows `J - I` admit no forest placement.** At a root `x` of the forest the column normal
is `e_x`, and `J - e_x` is the only vector of `J - I` orthogonal to it. -/
theorem not_forestPlaced_of_rows_complementBasis {n : ℕ}
    (A : Fin n → Fin (n + 1) → Fin (n + 1) → ZMod 2) {i i' : Fin n} (hii : i ≠ i')
    (hi : A i = complementBasis) (hi' : A i' = complementBasis) : ¬ ForestPlaced A := by
  rintro ⟨σ, p, h, τ, hp, hind, horth⟩
  obtain ⟨x, hx⟩ := exists_parent_eq_none p h hp
  have hc : τ (τ.symm x) = x := τ.apply_symm_apply x
  have h1 := horth i (τ.symm x)
  have h2 := horth i' (τ.symm x)
  rw [hc, hx] at h1 h2
  refine not_linearIndependent_of_rows_eq_of_unique_fit A σ (τ.symm x)
    (edgeVec (some x) none) hii (hi'.trans hi.symm) (fun k k' hk hk' => ?_) h1 h2 (hind _)
  rw [sum_edgeVec_root_mul, hi] at hk hk'
  exact (eq_of_complementBasis_apply_eq_zero hk).symm.trans
    (eq_of_complementBasis_apply_eq_zero hk')

/-- **Two equal rows with one even vector at every edge of a vertex admit no forest placement.**
The column of the vertex `z` has the normal of the edge `z - p z`, and `p z ≠ z`. -/
theorem not_forestPlaced_of_rows_eq_of_unique_fit {n : ℕ}
    (A : Fin n → Fin (n + 1) → Fin (n + 1) → ZMod 2) {i i' : Fin n} (hii : i ≠ i')
    (hrow : A i' = A i) (z : Fin (n + 1))
    (huniq : ∀ y, y ≠ some z → ∀ k k', ∑ j, edgeVec (some z) y j * A i k j = 0 →
      ∑ j, edgeVec (some z) y j * A i k' j = 0 → k = k') : ¬ ForestPlaced A := by
  rintro ⟨σ, p, h, τ, hp, hind, horth⟩
  have hpz : p z ≠ some z := fun he => lt_irrefl _ (hp z z he)
  have hc : τ (τ.symm z) = z := τ.apply_symm_apply z
  have h1 := horth i (τ.symm z)
  have h2 := horth i' (τ.symm z)
  rw [hc] at h1 h2
  exact not_linearIndependent_of_rows_eq_of_unique_fit A σ (τ.symm z) _ hii hrow
    (huniq (p z) hpz) h1 h2 (hind _)

/-- The basis `P_z = (J - e_z, e_z + e_k (k ≠ z))`: the cuts of the pairs `{z, k}` of the vertices
`0, ..., N - 1` and the root. -/
def pairStarBasis {N : ℕ} (z k : Fin N) : Fin N → ZMod 2 :=
  if k = z then complementBasis z else Pi.single z 1 + Pi.single k 1

/-- Every edge at the vertex `0` meets exactly one vector of `P_0` evenly (decide site). -/
theorem pairStarBasis_unique_fit : ∀ y : Option (Fin 6), y ≠ some 0 → ∀ k k' : Fin 6,
    ∑ j, edgeVec (some 0) y j * pairStarBasis 0 k j = 0 →
      ∑ j, edgeVec (some 0) y j * pairStarBasis 0 k' j = 0 → k = k' := by
  decide

/-- An inverse of the basis `P_0`. -/
def pairStarBasisInv : Matrix (Fin 6) (Fin 6) (ZMod 2) :=
  Matrix.of ![![1, 1, 1, 1, 1, 1], ![1, 0, 1, 1, 1, 1], ![1, 1, 0, 1, 1, 1], ![1, 1, 1, 0, 1, 1],
    ![1, 1, 1, 1, 0, 1], ![1, 1, 1, 1, 1, 0]]

/-- The inverse reads the identity (decide site). -/
theorem pairStarBasisInv_spec : ∀ i j : Fin 6,
    (pairStarBasisInv * Matrix.of (pairStarBasis (0 : Fin 6))) i j = if i = j then 1 else 0 := by
  decide

/-- `P_0` is a basis. -/
theorem pairStarBasis_linearIndependent :
    LinearIndependent (ZMod 2) (pairStarBasis (0 : Fin 6)) := by
  have h : pairStarBasisInv * Matrix.of (pairStarBasis (0 : Fin 6)) = 1 := by
    ext i j
    rw [Matrix.one_apply]
    exact pairStarBasisInv_spec i j
  have hd := congrArg Matrix.det h
  rw [Matrix.det_mul, Matrix.det_one] at hd
  exact (linearIndependent_iff_det_ne_zero (Matrix.of (pairStarBasis (0 : Fin 6)))).2
    fun h0 => by rw [h0, mul_zero] at hd; exact zero_ne_one hd

/-- The vector `e_0 + e_1` of `P_0` is neither a coordinate vector nor a vector of `J - I`
(decide site). -/
theorem pairStarBasis_one_ne : ∀ t : Fin 6,
    pairStarBasis (0 : Fin 6) 1 ≠ Pi.single t 1 ∧
      pairStarBasis (0 : Fin 6) 1 ≠ complementBasis t := by
  decide

/-- The frame `(e, e, J - I, J - I, uJ_0)`. -/
def complementTwiceFrame : Fin 5 → Fin 6 → Fin 6 → ZMod 2 :=
  twoWindowFrame complementBasis complementBasis allOnesRow

/-- The frame `(e, e, J - I, P_0, P_0)`. -/
def pairStarTwiceFrame : Fin 5 → Fin 6 → Fin 6 → ZMod 2 :=
  twoWindowFrame complementBasis (pairStarBasis 0) (pairStarBasis 0)

/-- **The frame `(e, e, J - I, J - I, uJ_0)` has no forest placement.** -/
theorem complementTwice_not_forestPlaced : ¬ ForestPlaced complementTwiceFrame :=
  not_forestPlaced_of_rows_complementBasis complementTwiceFrame (i := 2) (i' := 3) (by decide)
    (twoWindowFrame_two _ _ _) (twoWindowFrame_three _ _ _)

/-- **The frame `(e, e, J - I, P_0, P_0)` has no forest placement.** -/
theorem pairStarTwice_not_forestPlaced : ¬ ForestPlaced pairStarTwiceFrame := by
  have h3 : pairStarTwiceFrame 3 = pairStarBasis 0 := twoWindowFrame_three _ _ _
  have h4 : pairStarTwiceFrame 4 = pairStarBasis 0 := twoWindowFrame_four _ _ _
  refine not_forestPlaced_of_rows_eq_of_unique_fit pairStarTwiceFrame (i := 3) (i' := 4)
    (by decide) (h4.trans h3.symm) 0 fun y hy k k' hk hk' => ?_
  rw [h3] at hk hk'
  exact pairStarBasis_unique_fit y hy k k' hk hk'

/-- **The forest law fails on the class `(e, e, J - I, V, W)`**: bases `V`, `W`, each with a
vector that is not a coordinate vector, one of them with a vector outside `J - I`, need not have a
forest placement. -/
theorem not_forall_forestPlaced_twoWindowFrame :
    ¬ ∀ V W : Fin 6 → Fin 6 → ZMod 2, LinearIndependent (ZMod 2) V →
      LinearIndependent (ZMod 2) W → (∃ k, ∀ t, V k ≠ Pi.single t 1) →
      (∃ k, ∀ t, W k ≠ Pi.single t 1) →
      ((∃ k, ∀ t, V k ≠ complementBasis t) ∨ (∃ k, ∀ t, W k ≠ complementBasis t)) →
      ForestPlaced (twoWindowFrame complementBasis V W) := fun hall =>
  pairStarTwice_not_forestPlaced (hall _ _ pairStarBasis_linearIndependent
    pairStarBasis_linearIndependent ⟨1, fun t => (pairStarBasis_one_ne t).1⟩
    ⟨1, fun t => (pairStarBasis_one_ne t).1⟩ (Or.inl ⟨1, fun t => (pairStarBasis_one_ne t).2⟩))

/-- The placement of the frame `(e, e, J - I, J - I, uJ_0)`: row `i` puts its vector `σ i c`
into column `c`. -/
def complementTwicePlacement (i : Fin 5) : Equiv.Perm (Fin 6) where
  toFun c := (![![1, 2, 5, 3, 0, 4], ![3, 1, 2, 0, 4, 5], ![0, 5, 3, 4, 2, 1], ![5, 3, 4, 2, 1, 0],
    ![0, 5, 4, 2, 1, 3]] : Fin 5 → Fin 6 → Fin 6) i c
  invFun t := (![![4, 0, 1, 3, 5, 2], ![3, 1, 2, 0, 4, 5], ![0, 5, 4, 2, 3, 1], ![5, 4, 3, 1, 2, 0],
    ![0, 4, 3, 5, 2, 1]] : Fin 5 → Fin 6 → Fin 6) i t
  left_inv c := by fin_cases i <;> fin_cases c <;> rfl
  right_inv t := by fin_cases i <;> fin_cases t <;> rfl

/-- The normals `e_2 + e_4, e_0 + e_4, e_0 + e_1, e_1 + e_5, e_3 + e_5, e_0 + e_1 + e_2`:
the edges of the path `2 - 4 - 0 - 1 - 5 - 3` and one vector of weight three. -/
def complementTwiceNormal : Matrix (Fin 6) (Fin 6) (ZMod 2) :=
  Matrix.of ![![0, 0, 1, 0, 1, 0], ![1, 0, 0, 0, 1, 0], ![1, 1, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 1],
    ![0, 0, 0, 1, 0, 1], ![1, 1, 1, 0, 0, 0]]

/-- An inverse of the normals. -/
def complementTwiceNormalInv : Matrix (Fin 6) (Fin 6) (ZMod 2) :=
  Matrix.of ![![1, 1, 1, 0, 0, 1], ![1, 1, 0, 0, 0, 1], ![0, 0, 1, 0, 0, 1], ![1, 1, 0, 1, 1, 1],
    ![1, 0, 1, 0, 0, 1], ![1, 1, 0, 1, 0, 1]]

/-- The inverse reads the identity (decide site). -/
theorem complementTwiceNormalInv_spec : ∀ i j : Fin 6,
    (complementTwiceNormalInv * complementTwiceNormal) i j = if i = j then 1 else 0 := by
  decide

theorem complementTwiceNormal_det : complementTwiceNormal.det ≠ 0 := by
  have h : complementTwiceNormalInv * complementTwiceNormal = 1 := by
    ext i j
    rw [Matrix.one_apply]
    exact complementTwiceNormalInv_spec i j
  have hd := congrArg Matrix.det h
  rw [Matrix.det_mul, Matrix.det_one] at hd
  intro h0
  rw [h0, mul_zero] at hd
  exact zero_ne_one hd

/-- Every entry of column `c` is orthogonal to the normal `c` (decide site). -/
theorem complementTwiceNormal_spec : ∀ (i : Fin 5) (c : Fin 6),
    (complementTwiceNormal *ᵥ complementTwiceFrame i (complementTwicePlacement i c)) c = 0 := by
  decide

/-- A left inverse of column `c`: row `i` reads the coefficient of the entry of row
`i`. -/
def complementTwiceLeftInverse (c : Fin 6) : Matrix (Fin 5) (Fin 6) (ZMod 2) :=
  Matrix.of ((![
    ![![0, 1, 1, 0, 0, 0], ![0, 0, 1, 1, 0, 0], ![1, 0, 1, 0, 0, 0], ![0, 0, 1, 0, 0, 1],
      ![1, 0, 1, 0, 0, 1]],
    ![![1, 0, 1, 0, 0, 0], ![1, 1, 0, 0, 0, 0], ![0, 0, 0, 1, 0, 0], ![1, 0, 0, 1, 0, 0],
      ![1, 0, 0, 1, 0, 1]],
    ![![1, 0, 0, 0, 0, 1], ![1, 0, 1, 0, 0, 0], ![1, 0, 0, 1, 0, 0], ![0, 0, 0, 1, 0, 0],
      ![1, 0, 0, 1, 1, 0]],
    ![![0, 1, 0, 1, 0, 0], ![1, 1, 0, 0, 0, 0], ![0, 1, 0, 0, 1, 0], ![0, 0, 0, 0, 1, 0],
      ![0, 1, 1, 0, 1, 0]],
    ![![1, 0, 0, 1, 0, 0], ![0, 0, 0, 1, 1, 0], ![0, 0, 1, 1, 0, 0], ![0, 0, 1, 0, 0, 0],
      ![0, 1, 1, 1, 0, 0]],
    ![![1, 1, 0, 0, 1, 0], ![1, 1, 0, 0, 0, 1], ![1, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0],
      ![1, 1, 0, 1, 0, 0]]]
    : Fin 6 → Fin 5 → Fin 6 → ZMod 2) c)

/-- The left inverse reads the identity off column `c` (decide site). -/
theorem complementTwiceLeftInverse_spec : ∀ (c : Fin 6) (i j : Fin 5),
    (complementTwiceLeftInverse c *ᵥ complementTwiceFrame i (complementTwicePlacement i c)) j =
      if i = j then 1 else 0 := by
  decide

theorem complementTwicePlacement_column_indep (c : Fin 6) :
    LinearIndependent (ZMod 2) fun i => complementTwiceFrame i (complementTwicePlacement i c) := by
  have hstd := (linearIndependent_iff_det_ne_zero (1 : Matrix (Fin 5) (Fin 5) (ZMod 2))).2
    (by rw [Matrix.det_one]; exact one_ne_zero)
  refine LinearIndependent.of_comp (Matrix.mulVecLin (complementTwiceLeftInverse c)) ?_
  convert hstd using 1
  funext i j
  simp only [Function.comp_apply, Matrix.mulVecLin_apply]
  rw [Matrix.one_apply]
  exact complementTwiceLeftInverse_spec c i j

/-- **The frame `(e, e, J - I, J - I, uJ_0)` is placed**, with normals that are not a forest. -/
theorem complementTwice_placed :
    LinearIndependent (ZMod 2) (columnNormal complementTwiceFrame complementTwicePlacement) :=
  (linearIndependent_columnNormal_iff_coord _ _).2
    ⟨complementTwicePlacement_column_indep, complementTwiceNormal, complementTwiceNormal_det,
      complementTwiceNormal_spec⟩

/-- The placement of the frame `(e, e, J - I, P_0, P_0)`: row `i` puts its vector `σ i c` into
column `c`. -/
def pairStarTwicePlacement (i : Fin 5) : Equiv.Perm (Fin 6) where
  toFun c := (![![4, 1, 3, 5, 0, 2], ![5, 4, 1, 2, 3, 0], ![1, 3, 0, 5, 2, 4], ![2, 3, 5, 0, 4, 1],
    ![5, 2, 1, 3, 0, 4]] : Fin 5 → Fin 6 → Fin 6) i c
  invFun t := (![![4, 1, 5, 2, 0, 3], ![5, 2, 3, 4, 1, 0], ![2, 0, 4, 1, 5, 3], ![3, 5, 0, 1, 4, 2],
    ![4, 2, 1, 3, 5, 0]] : Fin 5 → Fin 6 → Fin 6) i t
  left_inv c := by fin_cases i <;> fin_cases c <;> rfl
  right_inv t := by fin_cases i <;> fin_cases t <;> rfl

/-- The normals `e_1, e_0 + e_2 + e_3, e_2 + e_4, e_1 + e_4, e_1 + e_5, e_3 + e_5`: the root edge
at `1`, the edges of the path `2 - 4 - 1 - 5 - 3` and one vector of weight three. -/
def pairStarTwiceNormal : Matrix (Fin 6) (Fin 6) (ZMod 2) :=
  Matrix.of ![![0, 1, 0, 0, 0, 0], ![1, 0, 1, 1, 0, 0], ![0, 0, 1, 0, 1, 0], ![0, 1, 0, 0, 1, 0],
    ![0, 1, 0, 0, 0, 1], ![0, 0, 0, 1, 0, 1]]

/-- An inverse of the normals. -/
def pairStarTwiceNormalInv : Matrix (Fin 6) (Fin 6) (ZMod 2) :=
  Matrix.of ![![0, 1, 1, 1, 1, 1], ![1, 0, 0, 0, 0, 0], ![1, 0, 1, 1, 0, 0], ![1, 0, 0, 0, 1, 1],
    ![1, 0, 0, 1, 0, 0], ![1, 0, 0, 0, 1, 0]]

/-- The inverse reads the identity (decide site). -/
theorem pairStarTwiceNormalInv_spec : ∀ i j : Fin 6,
    (pairStarTwiceNormalInv * pairStarTwiceNormal) i j = if i = j then 1 else 0 := by
  decide

theorem pairStarTwiceNormal_det : pairStarTwiceNormal.det ≠ 0 := by
  have h : pairStarTwiceNormalInv * pairStarTwiceNormal = 1 := by
    ext i j
    rw [Matrix.one_apply]
    exact pairStarTwiceNormalInv_spec i j
  have hd := congrArg Matrix.det h
  rw [Matrix.det_mul, Matrix.det_one] at hd
  intro h0
  rw [h0, mul_zero] at hd
  exact zero_ne_one hd

/-- Every entry of column `c` is orthogonal to the normal `c` (decide site). -/
theorem pairStarTwiceNormal_spec : ∀ (i : Fin 5) (c : Fin 6),
    (pairStarTwiceNormal *ᵥ pairStarTwiceFrame i (pairStarTwicePlacement i c)) c = 0 := by
  decide

/-- A left inverse of column `c`: row `i` reads the coefficient of the entry of row
`i`. -/
def pairStarTwiceLeftInverse (c : Fin 6) : Matrix (Fin 5) (Fin 6) (ZMod 2) :=
  Matrix.of ((![
    ![![0, 0, 0, 1, 1, 0], ![1, 0, 1, 1, 0, 1], ![0, 0, 0, 1, 0, 0], ![0, 0, 1, 1, 0, 0],
      ![1, 0, 1, 0, 0, 0]],
    ![![0, 1, 0, 0, 0, 1], ![0, 0, 0, 0, 1, 1], ![0, 0, 0, 0, 0, 1], ![1, 0, 1, 0, 0, 0],
      ![0, 0, 1, 0, 0, 1]],
    ![![0, 0, 1, 1, 0, 0], ![1, 1, 0, 0, 0, 1], ![0, 0, 1, 0, 0, 0], ![0, 0, 1, 0, 0, 1],
      ![1, 0, 1, 0, 0, 1]],
    ![![1, 0, 0, 1, 0, 1], ![0, 1, 1, 0, 0, 0], ![1, 1, 0, 1, 0, 0], ![1, 0, 0, 1, 0, 0],
      ![0, 1, 0, 1, 0, 0]],
    ![![1, 0, 1, 0, 1, 0], ![0, 1, 0, 1, 0, 0], ![0, 1, 1, 0, 0, 0], ![0, 1, 0, 0, 1, 0],
      ![0, 0, 1, 0, 0, 0]],
    ![![0, 0, 1, 1, 0, 0], ![1, 1, 0, 0, 1, 0], ![0, 0, 0, 1, 0, 0], ![0, 1, 0, 1, 0, 0],
      ![0, 0, 0, 0, 1, 0]]]
    : Fin 6 → Fin 5 → Fin 6 → ZMod 2) c)

/-- The left inverse reads the identity off column `c` (decide site). -/
theorem pairStarTwiceLeftInverse_spec : ∀ (c : Fin 6) (i j : Fin 5),
    (pairStarTwiceLeftInverse c *ᵥ pairStarTwiceFrame i (pairStarTwicePlacement i c)) j =
      if i = j then 1 else 0 := by
  decide

theorem pairStarTwicePlacement_column_indep (c : Fin 6) :
    LinearIndependent (ZMod 2) fun i => pairStarTwiceFrame i (pairStarTwicePlacement i c) := by
  have hstd := (linearIndependent_iff_det_ne_zero (1 : Matrix (Fin 5) (Fin 5) (ZMod 2))).2
    (by rw [Matrix.det_one]; exact one_ne_zero)
  refine LinearIndependent.of_comp (Matrix.mulVecLin (pairStarTwiceLeftInverse c)) ?_
  convert hstd using 1
  funext i j
  simp only [Function.comp_apply, Matrix.mulVecLin_apply]
  rw [Matrix.one_apply]
  exact pairStarTwiceLeftInverse_spec c i j

/-- **The frame `(e, e, J - I, P_0, P_0)` is placed**, with normals that are not a forest. -/
theorem pairStarTwice_placed :
    LinearIndependent (ZMod 2) (columnNormal pairStarTwiceFrame pairStarTwicePlacement) :=
  (linearIndependent_columnNormal_iff_coord _ _).2
    ⟨pairStarTwicePlacement_column_indep, pairStarTwiceNormal, pairStarTwiceNormal_det,
      pairStarTwiceNormal_spec⟩

/-- **Two members of the class `(e, e, J - I, V, W)` without forest placement, both placed.** -/
theorem twice_frames_placed_not_forestPlaced :
    (¬ ForestPlaced complementTwiceFrame ∧ ∃ σ : Fin 5 → Equiv.Perm (Fin 6),
      LinearIndependent (ZMod 2) (columnNormal complementTwiceFrame σ)) ∧
    (¬ ForestPlaced pairStarTwiceFrame ∧ ∃ σ : Fin 5 → Equiv.Perm (Fin 6),
      LinearIndependent (ZMod 2) (columnNormal pairStarTwiceFrame σ)) :=
  ⟨⟨complementTwice_not_forestPlaced, complementTwicePlacement, complementTwice_placed⟩,
    ⟨pairStarTwice_not_forestPlaced, pairStarTwicePlacement, pairStarTwice_placed⟩⟩

end RotaBinary
