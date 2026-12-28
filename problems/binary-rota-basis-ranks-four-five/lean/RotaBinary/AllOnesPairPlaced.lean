import RotaBinary.ForestNormals
import RotaBinary.AllOnesFramePlaced

/-!
# The frames `(e, e, J - I, uJ_s, uJ_t)` are placed

`uJ_s` is the coordinate basis of `𝔽₂⁶` with `e_s` replaced by the all-ones vector `J`
(`allOnesRowAt`). A permutation of the coordinates carries the frame
`(e, e, J - I, uJ_s, uJ_t)` to `(e, e, J - I, uJ_(π s), uJ_(π t))`
(`twoWindowFrame_allOnesRowAt_relabel`), and placements move along it
(`exists_columnNormal_of_relabel`), so the family has two orbits, `s = t` and `s ≠ t`.

The orbit `s = t` is the frame `allOnesFrame_placed`. For `s = 0`, `t = 1` the normals
`e_0, e_0 + e_1, e_0 + e_2, e_1 + e_3, e_1 + e_4, e_2 + e_5` are the edges of a tree with the root
edge at `0` (`linearIndependent_columnNormal_of_forest`). A normal of weight two kills `e_t` off its
edge, `J` always and `J - e_r` for `r` off its edge; the root edge at `0` kills `e_t` for `t ≠ 0`
and `J - e_0`. The coordinate `0` and `1` are needed three times, the others four times, `22` in
all, against `24 + 1` zeros of the normals; the three zeros left over are the coordinates `5` and
`3` of `J - e_r` in the two columns holding `J` and the unused zero `4` of the root column
(`allOnesPair_placed`). Hence every frame `(e, e, J - I, uJ_s, uJ_t)` is placed
(`allOnesRowAt_frame_placed`).

## decide sites

`allOnesPairPlacement` (inverse laws of five fixed permutations), `allOnesPairParent_depth` (one
fixed parent map), `allOnesPair_orth` (thirty entries against the fixed edge vectors),
`allOnesPairLeftInverse_spec` (fixed left inverses of the six columns), and the inequalities
`(1 : Fin 6) ≠ 0`, `(0 : Fin 6) ≠ 1` in `allOnesRowAt_frame_placed`.
-/

set_option autoImplicit false

namespace RotaBinary

open Matrix Finset

/-- The coordinate basis of `𝔽₂⁶` with `e_s` replaced by the all-ones vector `J`. -/
def allOnesRowAt (s k : Fin 6) : Fin 6 → ZMod 2 :=
  if k = s then fun _ => 1 else Pi.single k 1

theorem allOnesRowAt_zero : allOnesRowAt 0 = allOnesRow := by
  funext k
  simp [allOnesRowAt, allOnesRow]

/-- **Relabelled coordinates.** If a permutation `π` of the coordinates carries every vector
`A i k` to the vector `A' i (ρ i k)`, a placement of `A` gives a placement of `A'`. -/
theorem exists_columnNormal_of_relabel {n : ℕ}
    (A A' : Fin n → Fin (n + 1) → Fin (n + 1) → ZMod 2) (π : Equiv.Perm (Fin (n + 1)))
    (ρ : Fin n → Equiv.Perm (Fin (n + 1))) (hA : ∀ i k j, A' i (ρ i k) j = A i k (π.symm j))
    (h : ∃ σ : Fin n → Equiv.Perm (Fin (n + 1)), LinearIndependent (ZMod 2) (columnNormal A σ)) :
    ∃ σ : Fin n → Equiv.Perm (Fin (n + 1)), LinearIndependent (ZMod 2) (columnNormal A' σ) := by
  obtain ⟨σ, hσ⟩ := h
  rw [linearIndependent_columnNormal_iff_coord] at hσ
  obtain ⟨hind, g, hg, hz⟩ := hσ
  have hcol : ∀ i c, A' i (((σ i).trans (ρ i)) c) = fun j => A i (σ i c) (π.symm j) := by
    intro i c
    funext j
    rw [Equiv.trans_apply, hA]
  refine ⟨fun i => (σ i).trans (ρ i), ?_⟩
  rw [linearIndependent_columnNormal_iff_coord]
  refine ⟨fun c => ?_, g.submatrix id π.symm, ?_, fun i c => ?_⟩
  · have h1 := (hind c).map'
      (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) π.symm).toLinearMap (LinearEquiv.ker _)
    convert h1 using 1
    · funext i
      rw [hcol]
      funext j
      simp [LinearEquiv.funCongrLeft_apply, LinearMap.funLeft_apply]
    all_goals rfl
  · rw [det_permute']
    rcases Int.units_eq_one_or (Equiv.Perm.sign π.symm) with hs | hs <;> simp [hs, hg]
  · rw [hcol]
    have h2 := hz i c
    simp only [mulVec, dotProduct, submatrix_apply, id] at h2 ⊢
    exact (Equiv.sum_comp π.symm (fun k => g c k * A i (σ i c) k)).trans h2

/-- A permutation `π` of the coordinates carries the frame `(e, e, J - I, uJ_s, uJ_t)` to the
frame `(e, e, J - I, uJ_(π s), uJ_(π t))`, every row reordered by `π`. -/
theorem twoWindowFrame_allOnesRowAt_relabel (π : Equiv.Perm (Fin 6)) (s t : Fin 6) (i : Fin 5)
    (k j : Fin 6) :
    twoWindowFrame complementBasis (allOnesRowAt (π s)) (allOnesRowAt (π t)) i (π k) j =
      twoWindowFrame complementBasis (allOnesRowAt s) (allOnesRowAt t) i k (π.symm j) := by
  have hsingle : ∀ k : Fin 6, (Pi.single (π k) (1 : ZMod 2) : Fin 6 → ZMod 2) j =
      (Pi.single k (1 : ZMod 2) : Fin 6 → ZMod 2) (π.symm j) := by
    intro k
    simp only [Pi.single_apply, Equiv.symm_apply_eq]
  have hcomp : complementBasis (π k) j = complementBasis k (π.symm j) := by
    simp only [complementBasis, Equiv.symm_apply_eq]
  have hrow : ∀ u : Fin 6, allOnesRowAt (π u) (π k) j = allOnesRowAt u k (π.symm j) := by
    intro u
    by_cases hku : k = u
    · simp [allOnesRowAt, hku]
    · have hku' : π k ≠ π u := fun h => hku (π.injective h)
      simp only [allOnesRowAt, if_neg hku, if_neg hku']
      exact hsingle k
  fin_cases i
  · simp only [twoWindowFrame]
    exact hsingle k
  · simp only [twoWindowFrame]
    exact hsingle k
  · simp only [twoWindowFrame]
    exact hcomp
  · simp only [twoWindowFrame]
    exact hrow s
  · simp only [twoWindowFrame]
    exact hrow t

/-- The placement of the frame `(e, e, J - I, uJ_0, uJ_1)`: row `i` puts its vector `σ i c` into
column `c`. -/
def allOnesPairPlacement (i : Fin 5) : Equiv.Perm (Fin 6) where
  toFun c := (![![1, 2, 3, 4, 5, 0], ![5, 3, 1, 2, 0, 4], ![0, 4, 1, 5, 2, 3], ![2, 4, 5, 0, 3, 1],
    ![3, 5, 4, 0, 2, 1]] : Fin 5 → Fin 6 → Fin 6) i c
  invFun t := (![![5, 0, 1, 2, 3, 4], ![4, 2, 3, 1, 5, 0], ![0, 2, 4, 5, 1, 3], ![3, 5, 0, 4, 1, 2],
    ![3, 5, 4, 0, 2, 1]] : Fin 5 → Fin 6 → Fin 6) i t
  left_inv c := by fin_cases i <;> fin_cases c <;> rfl
  right_inv t := by fin_cases i <;> fin_cases t <;> rfl

/-- The tree of the normals: the root edge at `0` and the edges `0 - 1`, `0 - 2`, `1 - 3`,
`1 - 4`, `2 - 5`; vertex `c` is the lower end of the edge of column `c`. -/
def allOnesPairParent : Fin 6 → Option (Fin 6) :=
  ![none, some 0, some 0, some 1, some 1, some 2]

/-- The depth of a vertex in the tree `allOnesPairParent`. -/
def allOnesPairDepth : Fin 6 → ℕ := ![0, 1, 1, 2, 2, 2]

/-- The parent lies one level higher (decide site). -/
theorem allOnesPairParent_depth : ∀ x y : Fin 6,
    allOnesPairParent x = some y → allOnesPairDepth y < allOnesPairDepth x := by
  decide

/-- Every entry of column `c` is killed by the edge vector of the vertex `c` (decide site). -/
theorem allOnesPair_orth : ∀ (i : Fin 5) (c : Fin 6),
    ∑ j, edgeVec (some c) (allOnesPairParent c) j *
      twoWindowFrame complementBasis (allOnesRowAt 0) (allOnesRowAt 1) i
        (allOnesPairPlacement i c) j = 0 := by
  decide

/-- A left inverse of column `c` of the placement: row `i` reads the coefficient of the entry of
row `i`. -/
def allOnesPairLeftInverse (c : Fin 6) : Matrix (Fin 5) (Fin 6) (ZMod 2) :=
  Matrix.of ((![
    ![![0, 1, 0, 0, 1, 0], ![0, 0, 0, 0, 1, 1], ![0, 0, 0, 0, 1, 0],
      ![0, 0, 1, 0, 1, 0], ![0, 0, 0, 1, 1, 0]],
    ![![1, 0, 1, 0, 0, 0], ![1, 0, 0, 1, 0, 0], ![1, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 1, 0], ![1, 0, 0, 0, 0, 1]],
    ![![1, 0, 0, 1, 0, 0], ![0, 1, 0, 0, 0, 0], ![1, 0, 0, 0, 0, 0],
      ![1, 0, 0, 0, 0, 1], ![1, 0, 0, 0, 1, 0]],
    ![![0, 1, 0, 0, 1, 0], ![0, 1, 1, 0, 0, 0], ![0, 1, 0, 0, 0, 1],
      ![0, 0, 0, 0, 0, 1], ![1, 1, 0, 0, 0, 0]],
    ![![0, 1, 0, 0, 0, 1], ![1, 1, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0],
      ![0, 1, 0, 1, 0, 0], ![0, 0, 1, 0, 0, 0]],
    ![![1, 0, 1, 0, 0, 0], ![0, 0, 1, 0, 1, 0], ![0, 0, 1, 1, 0, 0],
      ![0, 1, 1, 0, 0, 0], ![0, 0, 0, 1, 0, 0]]]
    : Fin 6 → Fin 5 → Fin 6 → ZMod 2) c)

/-- The left inverse reads the identity off column `c` (decide site). -/
theorem allOnesPairLeftInverse_spec : ∀ (c : Fin 6) (i j : Fin 5),
    (allOnesPairLeftInverse c *ᵥ
      twoWindowFrame complementBasis (allOnesRowAt 0) (allOnesRowAt 1) i
        (allOnesPairPlacement i c)) j =
      if i = j then 1 else 0 := by
  decide

theorem allOnesPairPlacement_column_indep (c : Fin 6) :
    LinearIndependent (ZMod 2) fun i =>
      twoWindowFrame complementBasis (allOnesRowAt 0) (allOnesRowAt 1) i
        (allOnesPairPlacement i c) := by
  have hstd := (linearIndependent_iff_det_ne_zero (1 : Matrix (Fin 5) (Fin 5) (ZMod 2))).2
    (by rw [Matrix.det_one]; exact one_ne_zero)
  refine LinearIndependent.of_comp (Matrix.mulVecLin (allOnesPairLeftInverse c)) ?_
  convert hstd using 1
  funext i j
  simp only [Function.comp_apply, Matrix.mulVecLin_apply]
  rw [Matrix.one_apply]
  exact allOnesPairLeftInverse_spec c i j

/-- **The frame `(e, e, J - I, uJ_0, uJ_1)` is placed** with the normals of a rooted tree. -/
theorem allOnesPair_placed :
    LinearIndependent (ZMod 2) (columnNormal
      (twoWindowFrame complementBasis (allOnesRowAt 0) (allOnesRowAt 1)) allOnesPairPlacement) :=
  linearIndependent_columnNormal_of_forest _ _ allOnesPairParent allOnesPairDepth
    allOnesPairParent_depth 1 allOnesPairPlacement_column_indep fun i c => allOnesPair_orth i c

/-- **Every frame `(e, e, J - I, uJ_s, uJ_t)` is placed**: the orbit `s = t` from
`allOnesFrame_placed`, the orbit `s ≠ t` from `allOnesPair_placed`, moved by a permutation of the
coordinates. -/
theorem allOnesRowAt_frame_placed (s t : Fin 6) :
    ∃ σ : Fin 5 → Equiv.Perm (Fin 6), LinearIndependent (ZMod 2)
      (columnNormal (twoWindowFrame complementBasis (allOnesRowAt s) (allOnesRowAt t)) σ) := by
  by_cases hst : s = t
  · subst hst
    have h0 := twoWindowFrame_allOnesRowAt_relabel (Equiv.swap 0 s) 0 0
    rw [Equiv.swap_apply_left] at h0
    refine exists_columnNormal_of_relabel _ _ (Equiv.swap 0 s) (fun _ => Equiv.swap 0 s) h0 ?_
    rw [allOnesRowAt_zero]
    exact ⟨allOnesFramePlacement, allOnesFrame_placed⟩
  · have hne : Equiv.swap (0 : Fin 6) s 1 ≠ s := by
      rw [Equiv.swap_apply_def]
      split_ifs with h1 h2
      · exact absurd h1 (by decide)
      · rw [← h2]
        decide
      · exact h2
    set π : Equiv.Perm (Fin 6) := (Equiv.swap 0 s).trans (Equiv.swap (Equiv.swap 0 s 1) t)
      with hπ
    have hπ0 : π 0 = s := by
      rw [hπ, Equiv.trans_apply, Equiv.swap_apply_left]
      exact Equiv.swap_apply_of_ne_of_ne (Ne.symm hne) hst
    have hπ1 : π 1 = t := by
      rw [hπ, Equiv.trans_apply, Equiv.swap_apply_left]
    have hr := twoWindowFrame_allOnesRowAt_relabel π 0 1
    rw [hπ0, hπ1] at hr
    exact exists_columnNormal_of_relabel _ _ π (fun _ => π) hr
      ⟨allOnesPairPlacement, allOnesPair_placed⟩

end RotaBinary
