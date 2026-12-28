import RotaBinary.ForestForcedVector

/-!
# Tree-plus-one placements

Read the coordinates `0, ..., n` together with one more vertex `r`: a vector `g` is the even set of
vertices `supp g`, with `r` added when `g` has odd weight, and `edgeVec (some x) w` is the edge from
`x` to `w` (to `r` for `w = none`) of the complete graph on these `n + 2` vertices.

A **tree-plus-one placement** (`TreePlusOnePlaced`) has as column normals the edges of a spanning
tree of the complete graph with one vertex removed, and one more vector `g` whose even set holds
the removed vertex. In parent-map form (`TreeOneShape`): a rooted forest `p` and a vertex `z` that
is a leaf (no vertex has parent `z`) with `g z = 1`, the removed vertex being `z`; or `z` is the
only root (every other vertex has a parent) and `g` has odd weight, the removed vertex being `r`.
The column of `z` carries `g`, every other column the edge of its vertex (`treeOneVec`).

These normals are independent (`linearIndependent_treeOneVec`): the coordinate `z` in the first
case, the sum of the coordinates in the second, vanishes on the other edges and reads `1` on `g`,
and the forest law does the rest. So a tree-plus-one placement places the frame
(`TreePlusOnePlaced.exists_columnNormal`), and every forest placement is one: a vertex of largest
rank is a leaf and keeps its own edge (`ForestPlaced.treePlusOnePlaced`).

**Two rows `J - I` remove the vertex `r`** (`not_leaf_treePlusOne_of_rows_complementBasis`): in
the leaf case some vertex other than `z` is a root, its column has normal `e_x`, and `J - e_x` is
the only vector of `J - I` orthogonal to it. So every tree-plus-one placement of
`(e, e, J - I, J - I, W)` has five normals `e_x + e_y` forming a tree on the coordinates and one
normal of odd weight (`treeOneShape_root_of_complementTwice`).

The frames `(e, e, J - I, J - I, uJ_0)` and `(e, e, J - I, P_0, P_0)` are tree-plus-one placed
(`complementTwice_treePlusOnePlaced`, root case; `pairStarTwice_treePlusOnePlaced`, leaf case at
`z = 0`). Tree-plus-one placements move along permutations of the coordinates
(`TreePlusOnePlaced.relabel`), so every frame `(e, e, J - I, P_z, P_z)` is tree-plus-one placed
(`pairStarTwice_treePlusOnePlaced_all`).

## decide sites

The fixed parent maps against their ranks (`complementTwiceParent_depth`,
`pairStarTwiceParent_depth`), the inverse laws of two fixed permutations, the fixed normals against
the fixed tree-plus-one vectors (`complementTwiceNormal_eq`, `pairStarTwiceNormal_eq`), the shape
facts of the two fixed systems, the value `(1 : ZMod 2) + 1 = 0` and the inequality
`(2 : Fin 5) ≠ 3`.
-/

set_option autoImplicit false

namespace RotaBinary

open Matrix Finset

/-- The normals of a tree-plus-one system: `g` at the vertex `z`, the edge of `x` to its parent
at every other vertex. -/
def treeOneVec {n : ℕ} (p : Fin (n + 1) → Option (Fin (n + 1))) (z : Fin (n + 1))
    (g : Fin (n + 1) → ZMod 2) (x : Fin (n + 1)) : Fin (n + 1) → ZMod 2 :=
  if x = z then g else edgeVec (some x) (p x)

/-- The two shapes: `z` a leaf with `g z = 1`, or `z` the only root with `g` of odd weight. -/
def TreeOneShape {n : ℕ} (p : Fin (n + 1) → Option (Fin (n + 1))) (z : Fin (n + 1))
    (g : Fin (n + 1) → ZMod 2) : Prop :=
  ((∀ x, p x ≠ some z) ∧ g z = 1) ∨ ((∀ x, x ≠ z → p x ≠ none) ∧ ∑ j, g j = 1)

/-- The coordinate sum of an edge between two coordinate vertices vanishes. -/
theorem sum_edgeVec_some_some {n : ℕ} (x y : Fin (n + 1)) :
    ∑ j, edgeVec (some x) (some y) j = 0 := by
  have hs : ∀ w : Fin (n + 1),
      ∑ j, (if (some w : Option (Fin (n + 1))) = some j then (1 : ZMod 2) else 0) = 1 := by
    intro w
    simp
  simp only [edgeVec, Finset.sum_add_distrib, hs]
  decide

/-- A functional that vanishes on the edges of the vertices other than `z` and reads `1` on `g`:
the coordinate `z` in the leaf case, the coordinate sum in the root case. -/
theorem exists_functional_of_treeOneShape {n : ℕ} {p : Fin (n + 1) → Option (Fin (n + 1))}
    {z : Fin (n + 1)} {g : Fin (n + 1) → ZMod 2} (hs : TreeOneShape p z g) :
    ∃ φ : Fin (n + 1) → ZMod 2, (∀ x, x ≠ z → ∑ j, φ j * edgeVec (some x) (p x) j = 0) ∧
      ∑ j, φ j * g j = 1 := by
  rcases hs with ⟨hleaf, hg⟩ | ⟨hroot, hg⟩
  · refine ⟨Pi.single z 1, fun x hx => ?_, ?_⟩
    · rw [Finset.sum_eq_single z (fun j _ hj => by simp [hj]) (by simp)]
      have h1 : (some x : Option (Fin (n + 1))) ≠ some z := fun h => hx (Option.some_injective _ h)
      simp [edgeVec, h1, hleaf x]
    · rw [Finset.sum_eq_single z (fun j _ hj => by simp [hj]) (by simp)]
      simp [hg]
  · refine ⟨fun _ => 1, fun x hx => ?_, by simpa using hg⟩
    obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 (hroot x hx)
    simp only [one_mul, hy]
    exact sum_edgeVec_some_some x y

/-- **Tree plus one.** The normals of a tree-plus-one system are linearly independent. -/
theorem linearIndependent_treeOneVec {n : ℕ} (p : Fin (n + 1) → Option (Fin (n + 1)))
    (h : Fin (n + 1) → ℕ) (hp : ∀ x y, p x = some y → h y < h x) (z : Fin (n + 1))
    (g : Fin (n + 1) → ZMod 2) (hs : TreeOneShape p z g) :
    LinearIndependent (ZMod 2) (treeOneVec p z g) := by
  classical
  obtain ⟨φ, hφe, hφg⟩ := exists_functional_of_treeOneShape hs
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have key : ∑ j, φ j * (∑ x, c x • treeOneVec p z g x) j = c z := by
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm, Finset.sum_eq_single z]
    · simp only [treeOneVec, ↓reduceIte]
      have h1 : ∑ j, φ j * (c z * g j) = c z * ∑ j, φ j * g j := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [h1, hφg, mul_one]
    · intro x _ hx
      simp only [treeOneVec, if_neg hx]
      have h1 : ∑ j, φ j * (c x * edgeVec (some x) (p x) j) =
          c x * ∑ j, φ j * edgeVec (some x) (p x) j := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [h1, hφe x hx, mul_zero]
    · exact fun hz => absurd (Finset.mem_univ z) hz
  have hcz : c z = 0 := by
    rw [← key, hc]
    simp
  have hforest := Fintype.linearIndependent_iff.1 (linearIndependent_edgeVec_parent p h hp) c
  refine hforest ?_
  rw [← hc]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : x = z
  · subst hx
    simp [hcz]
  · simp [treeOneVec, hx]

/-- A **tree-plus-one placement** of a frame: orders `σ`, a rooted forest `p` with a rank `h`
that the parent lowers, a bijection `τ` of the columns onto the vertices, a vertex `z` and a
vector `g` of one of the two shapes, independent columns, and column `c` orthogonal to the
tree-plus-one vector of the vertex `τ c`. -/
def TreePlusOnePlaced {n : ℕ} (A : Fin n → Fin (n + 1) → Fin (n + 1) → ZMod 2) : Prop :=
  ∃ (σ : Fin n → Equiv.Perm (Fin (n + 1))) (p : Fin (n + 1) → Option (Fin (n + 1)))
    (h : Fin (n + 1) → ℕ) (τ : Equiv.Perm (Fin (n + 1))) (z : Fin (n + 1))
    (g : Fin (n + 1) → ZMod 2),
    (∀ x y, p x = some y → h y < h x) ∧ TreeOneShape p z g ∧
    (∀ c, LinearIndependent (ZMod 2) fun i => A i (σ i c)) ∧
    ∀ i c, ∑ j, treeOneVec p z g (τ c) j * A i (σ i c) j = 0

/-- A tree-plus-one placement places the frame. -/
theorem TreePlusOnePlaced.exists_columnNormal {n : ℕ}
    {A : Fin n → Fin (n + 1) → Fin (n + 1) → ZMod 2} (hA : TreePlusOnePlaced A) :
    ∃ σ : Fin n → Equiv.Perm (Fin (n + 1)), LinearIndependent (ZMod 2) (columnNormal A σ) := by
  obtain ⟨σ, p, h, τ, z, g, hp, hs, hind, horth⟩ := hA
  refine ⟨σ, (linearIndependent_columnNormal_iff_coord A σ).2 ⟨hind,
    Matrix.of fun c => treeOneVec p z g (τ c), ?_, fun i c => ?_⟩⟩
  · rw [← linearIndependent_iff_det_ne_zero]
    exact (linearIndependent_treeOneVec p h hp z g hs).comp τ τ.injective
  · simp only [mulVec, dotProduct, of_apply]
    exact horth i c

/-- A tree-plus-one placement from a normal matrix whose rows are the tree-plus-one vectors. -/
theorem treePlusOnePlaced_of_normal {n : ℕ} (A : Fin n → Fin (n + 1) → Fin (n + 1) → ZMod 2)
    (σ : Fin n → Equiv.Perm (Fin (n + 1))) (p : Fin (n + 1) → Option (Fin (n + 1)))
    (h : Fin (n + 1) → ℕ) (τ : Equiv.Perm (Fin (n + 1))) (z : Fin (n + 1))
    (g : Fin (n + 1) → ZMod 2) (hp : ∀ x y, p x = some y → h y < h x)
    (hs : TreeOneShape p z g) (hind : ∀ c, LinearIndependent (ZMod 2) fun i => A i (σ i c))
    (N : Matrix (Fin (n + 1)) (Fin (n + 1)) (ZMod 2))
    (hN : ∀ c j, N c j = treeOneVec p z g (τ c) j) (horth : ∀ i c, (N *ᵥ A i (σ i c)) c = 0) :
    TreePlusOnePlaced A :=
  ⟨σ, p, h, τ, z, g, hp, hs, hind, fun i c => by
    have h1 := horth i c
    simp only [mulVec, dotProduct, hN] at h1
    exact h1⟩

/-- **A forest placement is a tree-plus-one placement**: a vertex of largest rank is a leaf and
keeps its own edge. -/
theorem ForestPlaced.treePlusOnePlaced {n : ℕ}
    {A : Fin n → Fin (n + 1) → Fin (n + 1) → ZMod 2} (hA : ForestPlaced A) :
    TreePlusOnePlaced A := by
  obtain ⟨σ, p, h, τ, hp, hind, horth⟩ := hA
  obtain ⟨z, -, hz⟩ := Finset.exists_max_image Finset.univ h Finset.univ_nonempty
  have hleaf : ∀ x, p x ≠ some z := fun x hx =>
    absurd (hz x (Finset.mem_univ x)) (not_le.2 (hp x z hx))
  refine ⟨σ, p, h, τ, z, edgeVec (some z) (p z), hp, Or.inl ⟨hleaf, ?_⟩, hind, fun i c => ?_⟩
  · simp [edgeVec, hleaf z]
  · have h1 := horth i c
    by_cases hc : τ c = z
    · simp only [treeOneVec, if_pos hc]
      rw [hc] at h1
      exact h1
    · simp only [treeOneVec, if_neg hc]
      exact h1

/-- **Two rows `J - I` admit no tree-plus-one system of leaf shape**: a vertex other than `z` of
least rank is a root, its column has normal `e_x`, and only `J - e_x` of `J - I` is orthogonal
to it. -/
theorem not_leaf_treePlusOne_of_rows_complementBasis {n : ℕ}
    (A : Fin n → Fin (n + 1) → Fin (n + 1) → ZMod 2) {i i' : Fin n} (hii : i ≠ i')
    (hi : A i = complementBasis) (hi' : A i' = complementBasis)
    (σ : Fin n → Equiv.Perm (Fin (n + 1))) (p : Fin (n + 1) → Option (Fin (n + 1)))
    (h : Fin (n + 1) → ℕ) (τ : Equiv.Perm (Fin (n + 1))) (z : Fin (n + 1))
    (g : Fin (n + 1) → ZMod 2) (hp : ∀ x y, p x = some y → h y < h x)
    (hleaf : ∀ x, p x ≠ some z) (hind : ∀ c, LinearIndependent (ZMod 2) fun i => A i (σ i c))
    (horth : ∀ i c, ∑ j, treeOneVec p z g (τ c) j * A i (σ i c) j = 0) : False := by
  classical
  have hn : 0 < n := Fin.pos i
  obtain ⟨x0, hx0⟩ : ∃ x0 : Fin (n + 1), x0 ≠ z := by
    by_cases hz : z = 0
    · refine ⟨Fin.last n, fun he => ?_⟩
      rw [hz] at he
      have h1 := congrArg Fin.val he
      simp only [Fin.val_last, Fin.val_zero] at h1
      omega
    · exact ⟨0, fun he => hz he.symm⟩
  obtain ⟨x, hxS, hxmin⟩ := Finset.exists_min_image (Finset.univ.filter fun x => x ≠ z) h
    ⟨x0, by simp [hx0]⟩
  have hxz : x ≠ z := by simpa using hxS
  have hpx : p x = none := by
    rcases hpx : p x with _ | y
    · rfl
    · exfalso
      have hyz : y ≠ z := fun hy => hleaf x (by rw [hpx, hy])
      have h1 := hxmin y (by simp [hyz])
      have h2 := hp x y hpx
      omega
  have hc : τ (τ.symm x) = x := τ.apply_symm_apply x
  have h1 := horth i (τ.symm x)
  have h2 := horth i' (τ.symm x)
  simp only [treeOneVec, hc, hxz, if_false, hpx] at h1 h2
  refine not_linearIndependent_of_rows_eq_of_unique_fit A σ (τ.symm x)
    (edgeVec (some x) none) hii (hi'.trans hi.symm) (fun k k' hk hk' => ?_) h1 h2 (hind _)
  rw [sum_edgeVec_root_mul, hi] at hk hk'
  exact (eq_of_complementBasis_apply_eq_zero hk).symm.trans
    (eq_of_complementBasis_apply_eq_zero hk')

/-- **In `(e, e, J - I, J - I, W)` the removed vertex is `r`**: every tree-plus-one system of a
placement has the root shape, five edges `e_x + e_y` forming a tree on the coordinates and one
vector of odd weight. -/
theorem treeOneShape_root_of_complementTwice (W : Fin 6 → Fin 6 → ZMod 2)
    (σ : Fin 5 → Equiv.Perm (Fin 6)) (p : Fin 6 → Option (Fin 6)) (h : Fin 6 → ℕ)
    (τ : Equiv.Perm (Fin 6)) (z : Fin 6) (g : Fin 6 → ZMod 2)
    (hp : ∀ x y, p x = some y → h y < h x) (hs : TreeOneShape p z g)
    (hind : ∀ c, LinearIndependent (ZMod 2) fun i =>
      twoWindowFrame complementBasis complementBasis W i (σ i c))
    (horth : ∀ i c, ∑ j, treeOneVec p z g (τ c) j *
      twoWindowFrame complementBasis complementBasis W i (σ i c) j = 0) :
    (∀ x, x ≠ z → p x ≠ none) ∧ ∑ j, g j = 1 := by
  rcases hs with ⟨hleaf, -⟩ | hr
  · exact (not_leaf_treePlusOne_of_rows_complementBasis
      (twoWindowFrame complementBasis complementBasis W) (i := 2) (i' := 3) (by decide)
      (twoWindowFrame_two _ _ _) (twoWindowFrame_three _ _ _) σ p h τ z g hp hleaf hind
      horth).elim
  · exact hr

/-- **Relabelled coordinates.** If a permutation `π` of the coordinates carries every vector
`A i k` to the vector `A' i (ρ i k)`, a tree-plus-one placement of `A` gives one of `A'`. -/
theorem TreePlusOnePlaced.relabel {n : ℕ} {A A' : Fin n → Fin (n + 1) → Fin (n + 1) → ZMod 2}
    (π : Equiv.Perm (Fin (n + 1))) (ρ : Fin n → Equiv.Perm (Fin (n + 1)))
    (hA : ∀ i k j, A' i (ρ i k) j = A i k (π.symm j)) (hT : TreePlusOnePlaced A) :
    TreePlusOnePlaced A' := by
  obtain ⟨σ, p, h, τ, z, g, hp, hs, hind, horth⟩ := hT
  have hcol : ∀ i c, A' i (((σ i).trans (ρ i)) c) = fun j => A i (σ i c) (π.symm j) := by
    intro i c
    funext j
    rw [Equiv.trans_apply, hA]
  have hvec : ∀ x j, treeOneVec (fun y => (p (π.symm y)).map π) (π z) (fun j => g (π.symm j))
      (π x) j = treeOneVec p z g x (π.symm j) := by
    intro x j
    by_cases hx : x = z
    · subst hx
      simp [treeOneVec]
    · have hx' : π x ≠ π z := fun e => hx (π.injective e)
      simp only [treeOneVec, hx, hx', if_false, Equiv.symm_apply_apply]
      rcases hpx : p x with _ | y
      · simp [edgeVec, Equiv.eq_symm_apply]
      · simp [edgeVec, Equiv.eq_symm_apply]
  refine ⟨fun i => (σ i).trans (ρ i), fun y => (p (π.symm y)).map π, fun y => h (π.symm y),
    τ.trans π, π z, fun j => g (π.symm j), ?_, ?_, fun c => ?_, fun i c => ?_⟩
  · intro x y hxy
    rcases hpx : p (π.symm x) with _ | y'
    · simp [hpx] at hxy
    · simp only [hpx, Option.map_some, Option.some.injEq] at hxy
      subst hxy
      simpa using hp _ _ hpx
  · rcases hs with ⟨hleaf, hg⟩ | ⟨hroot, hg⟩
    · refine Or.inl ⟨fun x hx => ?_, by simpa using hg⟩
      rcases hpx : p (π.symm x) with _ | y'
      · simp [hpx] at hx
      · simp only [hpx, Option.map_some, Option.some.injEq] at hx
        exact hleaf _ (by rw [hpx, π.injective hx])
    · refine Or.inr ⟨fun x hx hnone => ?_, ?_⟩
      · have hxz : π.symm x ≠ z := fun e => hx (by rw [← e, Equiv.apply_symm_apply])
        exact hroot _ hxz (by simpa using hnone)
      · rw [Equiv.sum_comp π.symm g]
        exact hg
  · have h1 := (hind c).map'
      (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) π.symm).toLinearMap (LinearEquiv.ker _)
    convert h1 using 1
    · funext i
      rw [hcol]
      funext j
      simp [LinearEquiv.funCongrLeft_apply, LinearMap.funLeft_apply]
    all_goals rfl
  · simp only [Equiv.trans_apply, hA, hvec]
    exact (Equiv.sum_comp π.symm
      (fun k => treeOneVec p z g (τ c) k * A i (σ i c) k)).trans (horth i c)

/-- A permutation of the coordinates carries `P_z` to `P_(π z)`. -/
theorem pairStarBasis_relabel (π : Equiv.Perm (Fin 6)) (z k j : Fin 6) :
    pairStarBasis (π z) (π k) j = pairStarBasis z k (π.symm j) := by
  by_cases hk : k = z
  · subst hk
    simp only [pairStarBasis, if_true, complementBasis, Equiv.symm_apply_eq]
  · have hk' : π k ≠ π z := fun e => hk (π.injective e)
    simp only [pairStarBasis, if_neg hk, if_neg hk', Pi.add_apply, Pi.single_apply,
      Equiv.symm_apply_eq]

/-- A permutation `π` of the coordinates carries the frame `(e, e, J - I, P_z, P_z)` to the frame
`(e, e, J - I, P_(π z), P_(π z))`, every row reordered by `π`. -/
theorem twoWindowFrame_pairStarBasis_relabel (π : Equiv.Perm (Fin 6)) (z : Fin 6) (i : Fin 5)
    (k j : Fin 6) :
    twoWindowFrame complementBasis (pairStarBasis (π z)) (pairStarBasis (π z)) i (π k) j =
      twoWindowFrame complementBasis (pairStarBasis z) (pairStarBasis z) i k (π.symm j) := by
  have hsingle : (Pi.single (π k) (1 : ZMod 2) : Fin 6 → ZMod 2) j =
      (Pi.single k (1 : ZMod 2) : Fin 6 → ZMod 2) (π.symm j) := by
    simp only [Pi.single_apply, Equiv.symm_apply_eq]
  have hcomp : complementBasis (π k) j = complementBasis k (π.symm j) := by
    simp only [complementBasis, Equiv.symm_apply_eq]
  fin_cases i
  · simp only [twoWindowFrame]
    exact hsingle
  · simp only [twoWindowFrame]
    exact hsingle
  · simp only [twoWindowFrame]
    exact hcomp
  · simp only [twoWindowFrame]
    exact pairStarBasis_relabel π z k j
  · simp only [twoWindowFrame]
    exact pairStarBasis_relabel π z k j

/-- The tree of `(e, e, J - I, J - I, uJ_0)`: the path `2 - 4 - 0 - 1 - 5 - 3` rooted at `2`. -/
def complementTwiceParent : Fin 6 → Option (Fin 6) :=
  ![some 4, some 0, none, some 5, some 2, some 1]

/-- Ranks of the path rooted at `2`. -/
def complementTwiceDepth : Fin 6 → ℕ := ![2, 3, 0, 5, 1, 4]

/-- The parent lowers the rank (decide site). -/
theorem complementTwiceParent_depth : ∀ x y : Fin 6, complementTwiceParent x = some y →
    complementTwiceDepth y < complementTwiceDepth x := by
  decide

/-- Column `c` of `(e, e, J - I, J - I, uJ_0)` belongs to the vertex `complementTwiceVertex c`. -/
def complementTwiceVertex : Equiv.Perm (Fin 6) where
  toFun := ![4, 0, 1, 5, 3, 2]
  invFun := ![1, 2, 5, 4, 0, 3]
  left_inv c := by fin_cases c <;> rfl
  right_inv t := by fin_cases t <;> rfl

/-- The normals of `complementTwicePlacement` are the tree-plus-one vectors of the path rooted at
`2` with `g = e_0 + e_1 + e_2` at the root (decide site). -/
theorem complementTwiceNormal_eq : ∀ c j : Fin 6, Matrix.of.symm complementTwiceNormal c j =
    treeOneVec complementTwiceParent 2 ![1, 1, 1, 0, 0, 0] (complementTwiceVertex c) j := by
  decide

/-- **The frame `(e, e, J - I, J - I, uJ_0)` is tree-plus-one placed** (root shape). -/
theorem complementTwice_treePlusOnePlaced : TreePlusOnePlaced complementTwiceFrame :=
  treePlusOnePlaced_of_normal _ complementTwicePlacement complementTwiceParent
    complementTwiceDepth complementTwiceVertex 2 ![1, 1, 1, 0, 0, 0] complementTwiceParent_depth
    (Or.inr ⟨by decide, by rw [Fin.sum_univ_six]; decide⟩) complementTwicePlacement_column_indep
    complementTwiceNormal complementTwiceNormal_eq complementTwiceNormal_spec

/-- The forest of `(e, e, J - I, P_0, P_0)`: root edge at `1`, edges `1 - 4`, `4 - 2`, `1 - 5`,
`5 - 3`; the vertex `0` is a leaf whose edge is replaced. -/
def pairStarTwiceParent : Fin 6 → Option (Fin 6) :=
  ![none, none, some 4, some 5, some 1, some 1]

/-- Ranks of that forest. -/
def pairStarTwiceDepth : Fin 6 → ℕ := ![0, 0, 2, 2, 1, 1]

/-- The parent lowers the rank (decide site). -/
theorem pairStarTwiceParent_depth : ∀ x y : Fin 6, pairStarTwiceParent x = some y →
    pairStarTwiceDepth y < pairStarTwiceDepth x := by
  decide

/-- Column `c` of `(e, e, J - I, P_0, P_0)` belongs to the vertex `pairStarTwiceVertex c`. -/
def pairStarTwiceVertex : Equiv.Perm (Fin 6) where
  toFun := ![1, 0, 2, 4, 5, 3]
  invFun := ![1, 0, 2, 5, 3, 4]
  left_inv c := by fin_cases c <;> rfl
  right_inv t := by fin_cases t <;> rfl

/-- The normals of `pairStarTwicePlacement` are the tree-plus-one vectors of that forest with the
leaf `0` and `g = e_0 + e_2 + e_3` (decide site). -/
theorem pairStarTwiceNormal_eq : ∀ c j : Fin 6, Matrix.of.symm pairStarTwiceNormal c j =
    treeOneVec pairStarTwiceParent 0 ![1, 0, 1, 1, 0, 0] (pairStarTwiceVertex c) j := by
  decide

/-- **The frame `(e, e, J - I, P_0, P_0)` is tree-plus-one placed** (leaf shape at `0`). -/
theorem pairStarTwice_treePlusOnePlaced : TreePlusOnePlaced pairStarTwiceFrame :=
  treePlusOnePlaced_of_normal _ pairStarTwicePlacement pairStarTwiceParent pairStarTwiceDepth
    pairStarTwiceVertex 0 ![1, 0, 1, 1, 0, 0] pairStarTwiceParent_depth
    (Or.inl ⟨by decide, by decide⟩) pairStarTwicePlacement_column_indep pairStarTwiceNormal
    pairStarTwiceNormal_eq pairStarTwiceNormal_spec

/-- **Every frame `(e, e, J - I, P_z, P_z)` is tree-plus-one placed**: the frame at `z = 0`
moved by the transposition of `0` and `z`. -/
theorem pairStarTwice_treePlusOnePlaced_all (z : Fin 6) :
    TreePlusOnePlaced (twoWindowFrame complementBasis (pairStarBasis z) (pairStarBasis z)) := by
  have h0 := twoWindowFrame_pairStarBasis_relabel (Equiv.swap 0 z) 0
  rw [Equiv.swap_apply_left] at h0
  exact TreePlusOnePlaced.relabel (Equiv.swap 0 z) (fun _ => Equiv.swap 0 z) h0
    pairStarTwice_treePlusOnePlaced

end RotaBinary
