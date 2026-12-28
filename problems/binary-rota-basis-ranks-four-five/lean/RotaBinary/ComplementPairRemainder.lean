import RotaBinary.ComplementPairSupport
import RotaBinary.ColumnCoord

/-!
# The remainder of `R2' 5` is not empty

A frame of five bases of `𝔽₂⁶` holding the coordinate basis and the complement basis `J + e_t` as
two of its rows shares no subspace with these two rows in any dimension: for `1 ≤ k ≤ N - 2`, `k`
coordinate vectors and one complement vector are `k + 1` independent vectors
(`not_adapted_of_complementPair`), and a linear form vanishing on `N - 1` coordinate vectors and on
two complement vectors is zero (`not_adaptedHyperplane_of_complementPair`). Rows that are pairwise
different as sets leave two rows outside any three, so no basis repeats on all rows but three
(`not_rows_eq_but_free_of_distinct`).

The frame `complementTransvectionFrame`: row `0` the coordinate basis, row `1` the complement basis,
rows `2, 3, 4` the coordinate basis with `e_a` replaced by `e_a + e_(a+1)`, `a = 0, 2, 4`.

* `complementTransvectionFrame_mem_remainder`: independent rows, no common three-space after any
  change of coordinates, no flag `2 < 4 < 6`, no three rows equal to one basis.
* `complementTransvectionFrame_no_common_subspace`: no common subspace of dimension `1, 2, 4, 5`
  holding that many vectors of every row, after any change of coordinates.
* `complementTransvectionFrame_no_common_vector`: no vector lies in every row.
* `complementTransvectionFrame_not_rows_eq_but_free`: for at most three free rows the other rows are
  never one basis.
* `complementTransvectionFrame_placed`: the frame has a placement with independent column normals
  `e_c + e_(c+1)` (`c ≤ 4`) and `e_5`: rows `0, 2, 3, 4` turn cyclically (column `c` gets slot
  `c + 5, c + 2, c + 3, c + 4`), so that every column `c ≤ 4` holds the four coordinates outside
  `{c, c + 1}`, and the complement row puts `J + e_(c+2 mod 5)` into column `c ≤ 4` and `J + e_5`
  into column `5`.

## decide sites

All on the one fixed frame and its one fixed placement: `complementTransvectionFrame_distinct` (for
each of the 20 ordered pairs of rows a vector of the first row outside the second),
`complementTransvectionNormal_spec` (the 30 entries of the placement against their normals),
`complementTransvectionLeftInverse_spec` (a left inverse of each of the 6 columns). No table over
frames, placements or subspaces. -/

set_option autoImplicit false

namespace RotaBinary

open Matrix Finset Submodule

/-- **No common subspace of dimension `k`, `1 ≤ k ≤ N - 2`.** For a frame of `𝔽₂^(k+m)` with one
row the coordinate basis and one row the complement basis, no invertible change of coordinates and
no orders make every row hold `k` vectors of the span of the first `k` coordinates. -/
theorem not_adapted_of_complementPair {n k m : ℕ} (hk : 0 < k) (hm : 2 ≤ m)
    (A : Fin n → Fin (k + m) → Fin (k + m) → ZMod 2) (i0 i1 : Fin n)
    (hA0 : A i0 = fun t => Pi.single t 1) (hA1 : A i1 = complementBasis)
    (P : Matrix (Fin (k + m)) (Fin (k + m)) (ZMod 2)) (hP : P.det ≠ 0)
    (π : Fin n → Equiv.Perm (Fin (k + m))) :
    ¬ ∀ i (t : Fin k) (s : Fin m), (P *ᵥ A i (π i (Fin.castAdd m t))) (Fin.natAdd k s) = 0 := by
  intro hW
  have hli := linearIndependent_snoc_single_complementBasis (N := k + m) (k := k) (by omega)
    (fun t => π i0 (Fin.castAdd m t)) ((π i0).injective.comp (Fin.castAdd_injective k m))
    (π i1 (Fin.castAdd m ⟨0, hk⟩))
  have hker : LinearMap.ker (Matrix.mulVecLin P) = ⊥ :=
    Matrix.ker_mulVecLin_eq_bot_iff.2 fun v hv => Matrix.eq_zero_of_mulVec_eq_zero hP hv
  refine false_of_independent_support (Fin.castAdd m : Fin k → Fin (k + m)) _
    (hli.map' (Matrix.mulVecLin P) hker) fun i y hy => ?_
  have hyk : k ≤ (y : ℕ) := by
    by_contra hlt
    exact hy ⟨y, by omega⟩ (Fin.ext rfl)
  have hys : y = Fin.natAdd k (⟨(y : ℕ) - k, by omega⟩ : Fin m) := Fin.ext (by simp; omega)
  rw [hys]
  induction i using Fin.lastCases with
  | last =>
    simp only [Function.comp_apply, Fin.snoc_last, Matrix.mulVecLin_apply]
    rw [show complementBasis (π i1 (Fin.castAdd m ⟨0, hk⟩)) =
      A i1 (π i1 (Fin.castAdd m ⟨0, hk⟩)) by rw [hA1]]
    exact hW i1 _ _
  | cast t =>
    simp only [Function.comp_apply, Fin.snoc_castSucc, Matrix.mulVecLin_apply]
    rw [show (Pi.single (π i0 (Fin.castAdd m t)) 1 : Fin (k + m) → ZMod 2) =
      A i0 (π i0 (Fin.castAdd m t)) by rw [hA0]]
    exact hW i0 t _

/-- **No common hyperplane.** For a frame of `𝔽₂^(k+1)`, `2 ≤ k`, with one row the coordinate basis
and one row the complement basis, no invertible change of coordinates and no orders make every row
hold `k` vectors of the hyperplane of last coordinate zero: the last row of `P` would vanish off the
missing slot of the coordinate row and at that slot. -/
theorem not_adaptedHyperplane_of_complementPair {n k : ℕ} (hk : 2 ≤ k)
    (A : Fin n → Fin (k + 1) → Fin (k + 1) → ZMod 2) (i0 i1 : Fin n)
    (hA0 : A i0 = fun t => Pi.single t 1) (hA1 : A i1 = complementBasis)
    (P : Matrix (Fin (k + 1)) (Fin (k + 1)) (ZMod 2)) (hP : P.det ≠ 0)
    (π : Fin n → Equiv.Perm (Fin (k + 1))) :
    ¬ ∀ i (t : Fin k), (P *ᵥ A i (π i t.castSucc)) (Fin.last k) = 0 := by
  intro hW
  have hoff : ∀ s, s ≠ π i0 (Fin.last k) → P (Fin.last k) s = 0 := by
    intro s hs
    have hul : (π i0).symm s ≠ Fin.last k := fun h => hs (by rw [← h, Equiv.apply_symm_apply])
    obtain ⟨t, ht⟩ := Fin.exists_castSucc_eq.2 hul
    have h := hW i0 t
    rw [ht, Equiv.apply_symm_apply, hA0] at h
    simpa [Matrix.mulVec_single_one] using h
  obtain ⟨t, ht⟩ : ∃ t : Fin k, π i1 t.castSucc ≠ π i0 (Fin.last k) := by
    by_contra hno
    push Not at hno
    have h01 := (π i1).injective ((hno ⟨0, by omega⟩).trans (hno ⟨1, by omega⟩).symm)
    exact absurd (congrArg Fin.val h01) (by simp)
  have hx : P (Fin.last k) (π i0 (Fin.last k)) = 0 := by
    have h := hW i1 t
    rw [hA1] at h
    simp only [Matrix.mulVec, dotProduct] at h
    rw [Finset.sum_eq_single (π i0 (Fin.last k)) (fun s _ hs => by rw [hoff s hs, zero_mul])
      (fun h' => absurd (Finset.mem_univ _) h'), complementBasis_apply, if_neg (Ne.symm ht),
      mul_one] at h
    exact h
  refine hP (Matrix.det_eq_zero_of_row_eq_zero (Fin.last k) fun s => ?_)
  by_cases hs : s = π i0 (Fin.last k)
  · rw [hs]
    exact hx
  · exact hoff s hs

/-- Two rows that are both one basis `b` in some orders are equal as sets. -/
theorem false_of_rows_eq_of_ne_range {n N : ℕ} (A : Fin n → Fin N → Fin N → ZMod 2) {j1 j2 : Fin n}
    (hd : ∃ k, ∀ k', A j1 k ≠ A j2 k') (b : Fin N → Fin N → ZMod 2)
    (π : Fin n → Equiv.Perm (Fin N)) (h1 : ∀ t, A j1 (π j1 t) = b t)
    (h2 : ∀ t, A j2 (π j2 t) = b t) : False := by
  obtain ⟨k, hk⟩ := hd
  have h := h1 ((π j1).symm k)
  rw [Equiv.apply_symm_apply] at h
  exact hk (π j2 ((π j1).symm k)) (h.trans (h2 _).symm)

/-- **Pairwise different rows.** If the rows of a frame of `n` rows are pairwise different as sets
and `k + 2 ≤ n`, then for no `e : Fin k → Fin n`, basis `b` and orders are all rows outside the
image of `e` equal to `b`. -/
theorem not_rows_eq_but_free_of_distinct {n N k : ℕ} (hk : k + 2 ≤ n)
    (A : Fin n → Fin N → Fin N → ZMod 2) (hd : ∀ j1 j2, j1 ≠ j2 → ∃ k, ∀ k', A j1 k ≠ A j2 k')
    (e : Fin k → Fin n) (b : Fin N → Fin N → ZMod 2) (π : Fin n → Equiv.Perm (Fin N)) :
    ¬ ∀ i, (∀ j, e j ≠ i) → ∀ t, A i (π i t) = b t := by
  classical
  intro h
  have hc : 1 < ((Finset.univ.image e)ᶜ).card := by
    have himg := Finset.card_image_le (s := (Finset.univ : Finset (Fin k))) (f := e)
    rw [Finset.card_univ, Fintype.card_fin] at himg
    rw [Finset.card_compl, Fintype.card_fin]
    omega
  obtain ⟨j1, hj1, j2, hj2, hne⟩ := Finset.one_lt_card.1 hc
  have hout : ∀ j, j ∈ (Finset.univ.image e)ᶜ → ∀ s, e s ≠ j := fun j hj s hs =>
    Finset.mem_compl.1 hj (Finset.mem_image.2 ⟨s, Finset.mem_univ _, hs⟩)
  exact false_of_rows_eq_of_ne_range A (hd j1 j2 hne) b π (h j1 (hout j1 hj1))
    (h j2 (hout j2 hj2))

/-- Row `0` the coordinate basis, row `1` the complement basis `J + e_t`, rows `2, 3, 4` the
coordinate basis with `e_a` replaced by `e_a + e_(a+1)`, `a = 0, 2, 4`. -/
def complementTransvectionFrame (i : Fin 5) (t : Fin 6) : Fin 6 → ZMod 2 := fun s =>
  if (i : ℕ) = 1 then (if s = t then 0 else 1)
  else if s = t then 1
  else if 2 ≤ (i : ℕ) ∧ (t : ℕ) = 2 * ((i : ℕ) - 2) ∧ (s : ℕ) = (t : ℕ) + 1 then 1 else 0

theorem complementTransvectionFrame_zero :
    complementTransvectionFrame 0 = fun t => Pi.single t 1 := by
  funext t s
  simp [complementTransvectionFrame, Pi.single_apply, eq_comm]

theorem complementTransvectionFrame_one : complementTransvectionFrame 1 = complementBasis := by
  funext t s
  simp [complementTransvectionFrame, complementBasis]

/-- Every row is a basis: row `1` is the complement basis, the others are upper unitriangular. -/
theorem complementTransvectionFrame_indep (i : Fin 5) :
    LinearIndependent (ZMod 2) (complementTransvectionFrame i) := by
  by_cases h1 : (i : ℕ) = 1
  · have hi : i = 1 := Fin.ext h1
    subst hi
    rw [complementTransvectionFrame_one]
    exact linearIndependent_complementBasis ⟨3, rfl⟩
  · have hbt : (Matrix.of (complementTransvectionFrame i)).BlockTriangular id := by
      intro t s hst
      have hst' : (s : ℕ) < t := hst
      have hne : s ≠ t := ne_of_lt hst
      simp only [Matrix.of_apply, complementTransvectionFrame, if_neg h1, if_neg hne]
      rw [if_neg (by omega)]
    have hdet : (Matrix.of (complementTransvectionFrame i)).det ≠ 0 := by
      rw [Matrix.det_of_isUpperTriangular hbt,
        Finset.prod_eq_one fun t _ => by simp [complementTransvectionFrame, h1]]
      exact one_ne_zero
    exact (linearIndependent_iff_det_ne_zero (Matrix.of (complementTransvectionFrame i))).2 hdet

/-- The rows are pairwise different as sets (decide site). -/
theorem complementTransvectionFrame_distinct : ∀ i j : Fin 5, i ≠ j →
    ∃ k, ∀ k', complementTransvectionFrame i k ≠ complementTransvectionFrame j k' := by
  decide

/-- **The frame lies in the remainder of `R2' 5`**: independent rows, no common
three-space after any change of coordinates, no flag `2 < 4 < 6` for any grading, and no three rows
equal to one basis. -/
theorem complementTransvectionFrame_mem_remainder :
    (∀ i, LinearIndependent (ZMod 2) (complementTransvectionFrame i)) ∧
    (∀ P : Matrix (Fin 6) (Fin 6) (ZMod 2), P.det ≠ 0 → ∀ π : Fin 5 → Equiv.Perm (Fin 6),
      ¬ ∀ i (t s : Fin 3),
        (P *ᵥ complementTransvectionFrame i (π i (Fin.castAdd 3 t))) (Fin.natAdd 3 s) = 0) ∧
    (∀ (e : Fin 6 ≃ Fin 3 × Fin 2) (P : Matrix (Fin 6) (Fin 6) (ZMod 2)), P.det ≠ 0 →
      ∀ π : Fin 5 → Equiv.Perm (Fin 6), ¬ ∀ i (j : Fin 3) (t : Fin 2) x, j < (e x).1 →
        (P *ᵥ complementTransvectionFrame i (π i (e.symm (j, t)))) x = 0) ∧
    (∀ (e : Fin 2 → Fin 5) (b : Fin 6 → Fin 6 → ZMod 2) (π : Fin 5 → Equiv.Perm (Fin 6)),
      ¬ ∀ i, (∀ j, e j ≠ i) → ∀ t, complementTransvectionFrame i (π i t) = b t) :=
  ⟨complementTransvectionFrame_indep,
    fun P hP π => not_blockTriangular_of_complementPair complementTransvectionFrame 0 1
      complementTransvectionFrame_zero complementTransvectionFrame_one P hP π,
    fun e P hP π => not_graded_of_complementPair complementTransvectionFrame 0 1
      complementTransvectionFrame_zero complementTransvectionFrame_one e P hP π,
    fun e b π => not_rows_eq_but_free_of_distinct (by norm_num) complementTransvectionFrame
      complementTransvectionFrame_distinct e b π⟩

/-- **No common subspace of dimension `1, 2, 4, 5`** holding that many vectors of every row, after
any change of coordinates and in any orders. -/
theorem complementTransvectionFrame_no_common_subspace :
    (∀ P : Matrix (Fin 6) (Fin 6) (ZMod 2), P.det ≠ 0 → ∀ π : Fin 5 → Equiv.Perm (Fin 6),
      ¬ ∀ i (t : Fin 1) (s : Fin 5),
        (P *ᵥ complementTransvectionFrame i (π i (Fin.castAdd 5 t))) (Fin.natAdd 1 s) = 0) ∧
    (∀ P : Matrix (Fin 6) (Fin 6) (ZMod 2), P.det ≠ 0 → ∀ π : Fin 5 → Equiv.Perm (Fin 6),
      ¬ ∀ i (t : Fin 2) (s : Fin 4),
        (P *ᵥ complementTransvectionFrame i (π i (Fin.castAdd 4 t))) (Fin.natAdd 2 s) = 0) ∧
    (∀ P : Matrix (Fin 6) (Fin 6) (ZMod 2), P.det ≠ 0 → ∀ π : Fin 5 → Equiv.Perm (Fin 6),
      ¬ ∀ i (t : Fin 4) (s : Fin 2),
        (P *ᵥ complementTransvectionFrame i (π i (Fin.castAdd 2 t))) (Fin.natAdd 4 s) = 0) ∧
    (∀ P : Matrix (Fin 6) (Fin 6) (ZMod 2), P.det ≠ 0 → ∀ π : Fin 5 → Equiv.Perm (Fin 6),
      ¬ ∀ i (t : Fin 5), (P *ᵥ complementTransvectionFrame i (π i t.castSucc)) (Fin.last 5) = 0) :=
  ⟨fun P hP π => not_adapted_of_complementPair (k := 1) (m := 5) (by norm_num) (by norm_num)
      complementTransvectionFrame 0 1 complementTransvectionFrame_zero
      complementTransvectionFrame_one P hP π,
    fun P hP π => not_adapted_of_complementPair (k := 2) (m := 4) (by norm_num) (by norm_num)
      complementTransvectionFrame 0 1 complementTransvectionFrame_zero
      complementTransvectionFrame_one P hP π,
    fun P hP π => not_adapted_of_complementPair (k := 4) (m := 2) (by norm_num) (by norm_num)
      complementTransvectionFrame 0 1 complementTransvectionFrame_zero
      complementTransvectionFrame_one P hP π,
    fun P hP π => not_adaptedHyperplane_of_complementPair (k := 5) (by norm_num)
      complementTransvectionFrame 0 1 complementTransvectionFrame_zero
      complementTransvectionFrame_one P hP π⟩

/-- **No common vector**: a coordinate vector is never a complement vector in `𝔽₂⁶`. -/
theorem complementTransvectionFrame_no_common_vector (v : Fin 6 → ZMod 2) :
    ¬ ∀ i, v ∈ Set.range (complementTransvectionFrame i) := by
  intro h
  obtain ⟨t0, h0⟩ := h 0
  obtain ⟨t1, h1⟩ := h 1
  rw [complementTransvectionFrame_zero] at h0
  rw [complementTransvectionFrame_one] at h1
  have hli := linearIndependent_snoc_single_complementBasis (N := 6) (k := 1) (by norm_num)
    (fun _ => t0) (fun a b _ => Subsingleton.elim a b) t1
  have heq := hli.injective (a₁ := Fin.castSucc 0) (a₂ := Fin.last 1) (by
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
    exact h0.trans h1.symm)
  exact absurd heq (by decide)

/-- **At most three free rows do not reach the frame**: for `k ≤ 3` the rows outside `k` rows are
never one basis, so the hypothesis of `exists_columnNormal_of_rows_eq_but_free` fails for every `k ≤
3`. -/
theorem complementTransvectionFrame_not_rows_eq_but_free {k : ℕ} (hk : k ≤ 3) (e : Fin k → Fin 5)
    (b : Fin 6 → Fin 6 → ZMod 2) (π : Fin 5 → Equiv.Perm (Fin 6)) :
    ¬ ∀ i, (∀ j, e j ≠ i) → ∀ t, complementTransvectionFrame i (π i t) = b t :=
  not_rows_eq_but_free_of_distinct (by omega) complementTransvectionFrame
    complementTransvectionFrame_distinct e b π

/-- The placement of the frame: row `i` puts its slot `σ i c` into column `c`. -/
def complementTransvectionPlacement (i : Fin 5) : Equiv.Perm (Fin 6) where
  toFun c := (![![5, 0, 1, 2, 3, 4], ![2, 3, 4, 0, 1, 5], ![2, 3, 4, 5, 0, 1], ![3, 4, 5, 0, 1, 2],
    ![4, 5, 0, 1, 2, 3]] : Fin 5 → Fin 6 → Fin 6) i c
  invFun t := (![![1, 2, 3, 4, 5, 0], ![3, 4, 0, 1, 2, 5], ![4, 5, 0, 1, 2, 3], ![3, 4, 5, 0, 1, 2],
    ![2, 3, 4, 5, 0, 1]] : Fin 5 → Fin 6 → Fin 6) i t
  left_inv c := by fin_cases i <;> fin_cases c <;> rfl
  right_inv t := by fin_cases i <;> fin_cases t <;> rfl

/-- The normals of the placement: `e_c + e_(c+1)` for `c ≤ 4` and `e_5`. -/
def complementTransvectionNormal : Matrix (Fin 6) (Fin 6) (ZMod 2) :=
  Matrix.of fun c s => if s = c ∨ (c : ℕ) + 1 = s then 1 else 0

theorem complementTransvectionNormal_det : complementTransvectionNormal.det ≠ 0 := by
  have hbt : complementTransvectionNormal.BlockTriangular id := by
    intro c s hsc
    have hsc' : (s : ℕ) < c := hsc
    simp only [complementTransvectionNormal, Matrix.of_apply]
    rw [if_neg (by rintro (h | h) <;> [exact absurd (congrArg Fin.val h) (by omega); omega])]
  rw [Matrix.det_of_isUpperTriangular hbt,
    Finset.prod_eq_one fun c _ => by simp [complementTransvectionNormal]]
  exact one_ne_zero

/-- Every entry of column `c` is orthogonal to the normal `c` (decide site). -/
theorem complementTransvectionNormal_spec : ∀ (i : Fin 5) (c : Fin 6),
    (complementTransvectionNormal *ᵥ
      complementTransvectionFrame i (complementTransvectionPlacement i c)) c = 0 := by
  decide

/-- A left inverse of column `c` of the placement: row `i` reads the coefficient of the entry of
row `i`. -/
def complementTransvectionLeftInverse (c : Fin 6) : Matrix (Fin 5) (Fin 6) (ZMod 2) :=
  Matrix.of ((![
    ![![0, 0, 0, 0, 1, 1], ![1, 0, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0], ![1, 0, 0, 1, 0, 0],
      ![1, 0, 0, 0, 1, 0]],
    ![![1, 1, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0], ![0, 0, 0, 1, 0, 0], ![0, 1, 0, 0, 1, 0],
      ![0, 1, 0, 0, 0, 1]],
    ![![0, 1, 1, 0, 0, 0], ![0, 0, 1, 0, 0, 0], ![0, 0, 0, 0, 1, 0], ![0, 0, 1, 0, 0, 1],
      ![1, 0, 1, 0, 0, 0]],
    ![![0, 0, 1, 1, 0, 0], ![0, 0, 0, 1, 0, 0], ![0, 0, 0, 1, 0, 1], ![1, 0, 0, 0, 0, 0],
      ![0, 1, 0, 1, 0, 0]],
    ![![0, 0, 0, 1, 1, 0], ![0, 0, 0, 0, 1, 0], ![1, 0, 0, 0, 1, 0], ![1, 1, 0, 0, 1, 0],
      ![0, 0, 1, 0, 1, 0]],
    ![![1, 0, 0, 0, 1, 0], ![1, 0, 0, 0, 0, 0], ![1, 1, 0, 0, 0, 0], ![1, 0, 1, 0, 0, 0],
      ![0, 0, 1, 1, 0, 0]]] : Fin 6 → Fin 5 → Fin 6 → ZMod 2) c)

/-- The left inverse reads the identity off column `c` (decide site). -/
theorem complementTransvectionLeftInverse_spec : ∀ (c : Fin 6) (i j : Fin 5),
    (complementTransvectionLeftInverse c *ᵥ
      complementTransvectionFrame i (complementTransvectionPlacement i c)) j =
      if i = j then 1 else 0 := by
  decide

theorem complementTransvectionPlacement_column_indep (c : Fin 6) :
    LinearIndependent (ZMod 2) fun i =>
      complementTransvectionFrame i (complementTransvectionPlacement i c) := by
  have hstd := (linearIndependent_iff_det_ne_zero (1 : Matrix (Fin 5) (Fin 5) (ZMod 2))).2
    (by rw [Matrix.det_one]; exact one_ne_zero)
  refine LinearIndependent.of_comp (Matrix.mulVecLin (complementTransvectionLeftInverse c)) ?_
  convert hstd using 1
  funext i j
  simp only [Function.comp_apply, Matrix.mulVecLin_apply]
  rw [Matrix.one_apply]
  exact complementTransvectionLeftInverse_spec c i j

/-- **The fixed member of the remainder is placed**: independent column normals for the placement
`complementTransvectionPlacement` (normals `e_c + e_(c+1)`, `c ≤ 4`, and `e_5`). -/
theorem complementTransvectionFrame_placed :
    LinearIndependent (ZMod 2)
      (columnNormal complementTransvectionFrame complementTransvectionPlacement) :=
  (linearIndependent_columnNormal_iff_coord _ _).2
    ⟨complementTransvectionPlacement_column_indep, complementTransvectionNormal,
      complementTransvectionNormal_det, complementTransvectionNormal_spec⟩

/-- The remainder of `R2' 5` has a member, and that member is placed. -/
theorem exists_remainder_member_placed :
    ∃ A : Fin 5 → Fin 6 → Fin 6 → ZMod 2,
      ((∀ i, LinearIndependent (ZMod 2) (A i)) ∧
        (∀ P : Matrix (Fin 6) (Fin 6) (ZMod 2), P.det ≠ 0 → ∀ π : Fin 5 → Equiv.Perm (Fin 6),
          ¬ ∀ i (t s : Fin 3), (P *ᵥ A i (π i (Fin.castAdd 3 t))) (Fin.natAdd 3 s) = 0) ∧
        (∀ (e : Fin 6 ≃ Fin 3 × Fin 2) (P : Matrix (Fin 6) (Fin 6) (ZMod 2)), P.det ≠ 0 →
          ∀ π : Fin 5 → Equiv.Perm (Fin 6), ¬ ∀ i (j : Fin 3) (t : Fin 2) x, j < (e x).1 →
            (P *ᵥ A i (π i (e.symm (j, t)))) x = 0) ∧
        (∀ (e : Fin 2 → Fin 5) (b : Fin 6 → Fin 6 → ZMod 2) (π : Fin 5 → Equiv.Perm (Fin 6)),
          ¬ ∀ i, (∀ j, e j ≠ i) → ∀ t, A i (π i t) = b t)) ∧
      ∃ σ : Fin 5 → Equiv.Perm (Fin 6), LinearIndependent (ZMod 2) (columnNormal A σ) :=
  ⟨complementTransvectionFrame, complementTransvectionFrame_mem_remainder,
    complementTransvectionPlacement, complementTransvectionFrame_placed⟩

end RotaBinary
