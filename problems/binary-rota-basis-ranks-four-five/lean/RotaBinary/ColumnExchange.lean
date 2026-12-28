import RotaBinary.AlphabetRepeatedLabels
import RotaBinary.TransvectionAlphabetChain

/-!
# The third column type: one vector exchanged inside a column

**Exchange in an independent family** (`linearIndependent_update_of_linearMap`). If a functional
kills every member of a linearly independent family but the member `j`, the family with the member
`j` replaced by a vector on which the functional does not vanish is independent.

**Row replacement law** (`linearIndependent_columnNormal_of_forest_replace`). Take a placement whose
normals are the edge vectors of a rooted forest and whose columns have left inverses `M c`. Fix
every row but row `j`. Column `c` accepts a vector `u` when the edge vector of `c` kills `u` and row
`j` of `M c` reads `1` on `u`; the accepted vectors form a coset of the span of the other entries
inside the hyperplane of the column. Any row `R` with an order `ρ` that puts into every column a
vector it accepts gives a placement with the same normals.

**The third column type** (`linearIndependent_columnNormal_of_forest_exchange`). The vector of row
`j` in column `c0` may be replaced by any vector the column accepts. In a column of the column-type
law with the edge `{x, y}`, the vector `J - e_r` and the unit `e_k` of row `j`, the column accepts
`v` iff `v_x = v_y ≠ v_k` (`r ≠ k`) or `v_x = v_y`, `v_k = 1` (`r = k`); the root column accepts `v`
iff `v_ρ = 0` and `v_(s*) ≠ v_k`. The unit `e_t` then appears `6 - deg t - [t ∈ E] - [t ∈ {ρ, s*}] -
[t = k]` times.

**Four exchange families.** The placed frames `(J - I, e, uJ_0, uJ_1, uJ_2)`, `(J - I, uJ_0, uJ_1,
uJ_2, uJ_3)`, `(J - I, uJ_0, uJ_0, uJ_1, uJ_2)` and `(J - I, uJ_0, uJ_0, e, uJ_1)` stay placed after
the exchange of any vector of any row for any vector its column accepts
(`complementUnitFrame_exchange_placed`, `allOnesQuadFrame_exchange_placed`,
`doubleOnesFrame_exchange_placed`, `doubleOnesUnitFrame_exchange_placed`).

**A frame with one vector of weight three.** The row `uJ_2` with `e_0` replaced by `e_1 + e_2 + e_5`
gives `(J - I, e, uJ_0, uJ_1, R)` (`thirdTypeFrame`): it has five pairwise distinct rows, lies in
the remainder of `R2' 5`, has no chain at its row `4` (the other rows are those of
`complementUnitFrame`), and is placed by the exchange in column `5` (`thirdTypeFrame_mem_placed`).

## decide sites

`allOnesRowAt_two_add_apply` (one fixed row against one fixed functional), `thirdTypeVector_accept`
(one fixed vector against the fixed edge vector and the fixed left inverse of column `5`),
`linearIndependent_thirdTypeRow` (one fixed vector against the same functional),
`thirdTypeFrame_apply` (two fixed frames entry by entry), `thirdTypeFrame_rows_ne` (five fixed
rows), the value `(4 : Fin 5) ≠ 0`.
-/

set_option autoImplicit false

namespace RotaBinary

open Matrix Finset

/-- **Exchange in an independent family**: the member `j` may be replaced by a vector on which a
functional killing the other members does not vanish. -/
theorem linearIndependent_update_of_linearMap {K V ι : Type*} [Field K] [AddCommGroup V]
    [Module K V] [Finite ι] [DecidableEq ι] (f : ι → V) (hf : LinearIndependent K f) (j : ι)
    (v : V) (l : V →ₗ[K] K) (hl : ∀ i, i ≠ j → l (f i) = 0) (hv : l v ≠ 0) :
    LinearIndependent K (Function.update f j v) := by
  cases nonempty_fintype ι
  rw [Fintype.linearIndependent_iff] at hf ⊢
  intro g hg
  have hj : g j = 0 := by
    have h := congrArg l hg
    rw [map_sum, map_zero, Finset.sum_eq_single j] at h
    · rw [map_smul, Function.update_self, smul_eq_mul] at h
      exact (mul_eq_zero.1 h).resolve_right hv
    · intro i _ hij
      rw [map_smul, Function.update_of_ne hij, hl i hij, smul_zero]
    · intro h
      exact absurd (Finset.mem_univ j) h
  have hsum : ∑ i, g i • f i = 0 := by
    rw [← hg]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hij : i = j
    · subst hij
      rw [hj, zero_smul, zero_smul]
    · rw [Function.update_of_ne hij]
  exact hf g hsum

/-- A family with a left inverse is linearly independent. -/
theorem linearIndependent_of_leftInverse {n m : ℕ} (v : Fin n → Fin m → ZMod 2)
    (M : Matrix (Fin n) (Fin m) (ZMod 2)) (h : ∀ i j, (M *ᵥ v i) j = if i = j then 1 else 0) :
    LinearIndependent (ZMod 2) v := by
  refine LinearIndependent.of_comp (Matrix.mulVecLin M) ?_
  convert Pi.linearIndependent_single_one (Fin n) (ZMod 2) using 1
  funext i j
  simp only [Function.comp_apply, Matrix.mulVecLin_apply]
  rw [h i j, Pi.single_apply]
  by_cases hij : i = j
  · rw [if_pos hij, if_pos hij.symm]
  · rw [if_neg hij, if_neg fun e => hij e.symm]

/-- **Row replacement law.** In a forest placement with column left inverses `M`, row `j` may be
replaced by any row `R` with an order `ρ` that puts into every column a vector killed by its edge
vector on which row `j` of its left inverse reads `1`. -/
theorem linearIndependent_columnNormal_of_forest_replace {n : ℕ}
    (A : Fin n → Fin (n + 1) → Fin (n + 1) → ZMod 2) (σ : Fin n → Equiv.Perm (Fin (n + 1)))
    (p : Fin (n + 1) → Option (Fin (n + 1))) (h : Fin (n + 1) → ℕ)
    (hp : ∀ x y, p x = some y → h y < h x) (τ : Equiv.Perm (Fin (n + 1)))
    (M : Fin (n + 1) → Matrix (Fin n) (Fin (n + 1)) (ZMod 2))
    (hM : ∀ c i j, (M c *ᵥ A i (σ i c)) j = if i = j then 1 else 0)
    (horth : ∀ i c, ∑ x, edgeVec (some (τ c)) (p (τ c)) x * A i (σ i c) x = 0)
    (j : Fin n) (R : Fin (n + 1) → Fin (n + 1) → ZMod 2) (ρ : Equiv.Perm (Fin (n + 1)))
    (hRo : ∀ c, ∑ x, edgeVec (some (τ c)) (p (τ c)) x * R (ρ c) x = 0)
    (hRl : ∀ c, (M c *ᵥ R (ρ c)) j = 1) :
    LinearIndependent (ZMod 2)
      (columnNormal (Function.update A j R) (Function.update σ j ρ)) := by
  have hcol : ∀ c, (fun i => Function.update A j R i (Function.update σ j ρ i c)) =
      Function.update (fun i => A i (σ i c)) j (R (ρ c)) := by
    intro c
    funext i
    by_cases hij : i = j
    · subst hij
      simp only [Function.update_self]
    · simp only [Function.update_of_ne hij]
  refine linearIndependent_columnNormal_of_forest _ _ p h hp τ (fun c => ?_) (fun i c => ?_)
  · rw [hcol c]
    refine linearIndependent_update_of_linearMap _
      (linearIndependent_of_leftInverse _ (M c) (hM c)) j (R (ρ c))
      ((LinearMap.proj j).comp (Matrix.mulVecLin (M c))) (fun i hij => ?_) ?_
    · simp only [LinearMap.comp_apply, Matrix.mulVecLin_apply, LinearMap.proj_apply]
      rw [hM c i j, if_neg hij]
    · simp only [LinearMap.comp_apply, Matrix.mulVecLin_apply, LinearMap.proj_apply]
      rw [hRl c]
      exact one_ne_zero
  · by_cases hij : i = j
    · subst hij
      simp only [Function.update_self]
      exact hRo c
    · simp only [Function.update_of_ne hij]
      exact horth i c

/-- **The third column type.** In a forest placement with column left inverses `M`, the vector of
row `j` in column `c0` may be replaced by any `v` killed by the edge vector of `c0` on which row
`j` of `M c0` reads `1`; the placement and its normals stay. -/
theorem linearIndependent_columnNormal_of_forest_exchange {n : ℕ}
    (A : Fin n → Fin (n + 1) → Fin (n + 1) → ZMod 2) (σ : Fin n → Equiv.Perm (Fin (n + 1)))
    (p : Fin (n + 1) → Option (Fin (n + 1))) (h : Fin (n + 1) → ℕ)
    (hp : ∀ x y, p x = some y → h y < h x) (τ : Equiv.Perm (Fin (n + 1)))
    (M : Fin (n + 1) → Matrix (Fin n) (Fin (n + 1)) (ZMod 2))
    (hM : ∀ c i j, (M c *ᵥ A i (σ i c)) j = if i = j then 1 else 0)
    (horth : ∀ i c, ∑ x, edgeVec (some (τ c)) (p (τ c)) x * A i (σ i c) x = 0)
    (j : Fin n) (c0 : Fin (n + 1)) (v : Fin (n + 1) → ZMod 2)
    (hvo : ∑ x, edgeVec (some (τ c0)) (p (τ c0)) x * v x = 0)
    (hvl : (M c0 *ᵥ v) j = 1) :
    LinearIndependent (ZMod 2)
      (columnNormal (Function.update A j (Function.update (A j) (σ j c0) v)) σ) := by
  have key := linearIndependent_columnNormal_of_forest_replace A σ p h hp τ M hM horth j
    (Function.update (A j) (σ j c0) v) (σ j)
    (fun c => by
      by_cases hc : c = c0
      · subst hc
        rw [Function.update_self]
        exact hvo
      · rw [Function.update_of_ne ((σ j).injective.ne hc)]
        exact horth j c)
    (fun c => by
      by_cases hc : c = c0
      · subst hc
        rw [Function.update_self]
        exact hvl
      · rw [Function.update_of_ne ((σ j).injective.ne hc), hM c j j, if_pos rfl])
  rwa [Function.update_eq_self] at key

/-- **Exchange family of `(J - I, e, uJ_0, uJ_1, uJ_2)`.** -/
theorem complementUnitFrame_exchange_placed (j : Fin 5) (c0 : Fin 6) (v : Fin 6 → ZMod 2)
    (hvo : ∑ x, edgeVec (some c0) (complementUnitParent c0) x * v x = 0)
    (hvl : (complementUnitLeftInverse c0 *ᵥ v) j = 1) :
    LinearIndependent (ZMod 2) (columnNormal (Function.update complementUnitFrame j
      (Function.update (complementUnitFrame j) (complementUnitPlacement j c0) v))
      complementUnitPlacement) :=
  linearIndependent_columnNormal_of_forest_exchange _ _ complementUnitParent complementUnitDepth
    complementUnitParent_depth 1 complementUnitLeftInverse complementUnitLeftInverse_spec
    (fun i c => complementUnit_orth i c) j c0 v hvo hvl

/-- **Exchange family of `(J - I, uJ_0, uJ_1, uJ_2, uJ_3)`.** -/
theorem allOnesQuadFrame_exchange_placed (j : Fin 5) (c0 : Fin 6) (v : Fin 6 → ZMod 2)
    (hvo : ∑ x, edgeVec (some c0) (allOnesQuadParent c0) x * v x = 0)
    (hvl : (allOnesQuadLeftInverse c0 *ᵥ v) j = 1) :
    LinearIndependent (ZMod 2) (columnNormal (Function.update allOnesQuadFrame j
      (Function.update (allOnesQuadFrame j) (allOnesQuadPlacement j c0) v))
      allOnesQuadPlacement) :=
  linearIndependent_columnNormal_of_forest_exchange _ _ allOnesQuadParent allOnesQuadDepth
    allOnesQuadParent_depth 1 allOnesQuadLeftInverse allOnesQuadLeftInverse_spec
    (fun i c => allOnesQuad_orth i c) j c0 v hvo hvl

/-- **Exchange family of `(J - I, uJ_0, uJ_0, uJ_1, uJ_2)`.** -/
theorem doubleOnesFrame_exchange_placed (j : Fin 5) (c0 : Fin 6) (v : Fin 6 → ZMod 2)
    (hvo : ∑ x, edgeVec (some c0) (spiderParent c0) x * v x = 0)
    (hvl : (doubleOnesLeftInverse c0 *ᵥ v) j = 1) :
    LinearIndependent (ZMod 2) (columnNormal (Function.update doubleOnesFrame j
      (Function.update (doubleOnesFrame j) (doubleOnesPlacement j c0) v))
      doubleOnesPlacement) :=
  linearIndependent_columnNormal_of_forest_exchange _ _ spiderParent spiderDepth
    spiderParent_depth 1 doubleOnesLeftInverse doubleOnesLeftInverse_spec
    (fun i c => doubleOnes_orth i c) j c0 v hvo hvl

/-- **Exchange family of `(J - I, uJ_0, uJ_0, e, uJ_1)`.** -/
theorem doubleOnesUnitFrame_exchange_placed (j : Fin 5) (c0 : Fin 6) (v : Fin 6 → ZMod 2)
    (hvo : ∑ x, edgeVec (some c0) (doubleStarParent c0) x * v x = 0)
    (hvl : (doubleOnesUnitLeftInverse c0 *ᵥ v) j = 1) :
    LinearIndependent (ZMod 2) (columnNormal (Function.update doubleOnesUnitFrame j
      (Function.update (doubleOnesUnitFrame j) (doubleOnesUnitPlacement j c0) v))
      doubleOnesUnitPlacement) :=
  linearIndependent_columnNormal_of_forest_exchange _ _ doubleStarParent doubleStarDepth
    doubleStarParent_depth 1 doubleOnesUnitLeftInverse doubleOnesUnitLeftInverse_spec
    (fun i c => doubleOnesUnit_orth i c) j c0 v hvo hvl

/-- The vector `e_1 + e_2 + e_5`. -/
def thirdTypeVector : Fin 6 → ZMod 2 := Pi.single 1 1 + Pi.single 2 1 + Pi.single 5 1

/-- The row `uJ_2` with `e_0` replaced by `e_1 + e_2 + e_5`. -/
def thirdTypeRow : Fin 6 → Fin 6 → ZMod 2 := Function.update (allOnesRowAt 2) 0 thirdTypeVector

/-- The frame `(J - I, e, uJ_0, uJ_1, R)` with `R` the row `thirdTypeRow`. -/
def thirdTypeFrame : Fin 5 → Fin 6 → Fin 6 → ZMod 2 :=
  ![complementBasis, fun t => Pi.single t 1, allOnesRowAt 0, allOnesRowAt 1, thirdTypeRow]

/-- The functional `x ↦ x_0 + x_2` kills every vector of `uJ_2` but `e_0` (decide site). -/
theorem allOnesRowAt_two_add_apply : ∀ k : Fin 6, k ≠ 0 →
    allOnesRowAt 2 k 0 + allOnesRowAt 2 k 2 = 0 := by
  decide

/-- **The row with the vector of weight three is a basis**: the exchange of `e_0` in `uJ_2`. -/
theorem linearIndependent_thirdTypeRow : LinearIndependent (ZMod 2) thirdTypeRow := by
  refine linearIndependent_update_of_linearMap (allOnesRowAt 2) (linearIndependent_allOnesRowAt 2)
    0 thirdTypeVector (LinearMap.proj (R := ZMod 2) (φ := fun _ : Fin 6 => ZMod 2) 0 +
      LinearMap.proj (R := ZMod 2) (φ := fun _ : Fin 6 => ZMod 2) 2) (fun k hk => ?_) ?_
  · simp only [LinearMap.add_apply, LinearMap.proj_apply]
    exact allOnesRowAt_two_add_apply k hk
  · simp only [LinearMap.add_apply, LinearMap.proj_apply]
    decide

/-- The frame is the exchange of `e_0` in row `4` of `complementUnitFrame`, entry by entry
(decide site). -/
theorem thirdTypeFrame_apply : ∀ (i : Fin 5) (k d : Fin 6), thirdTypeFrame i k d =
    Function.update complementUnitFrame 4 (Function.update (complementUnitFrame 4)
      (complementUnitPlacement 4 5) thirdTypeVector) i k d := by
  decide

/-- The vector `e_1 + e_2 + e_5` is accepted by column `5` at row `4` (decide site). -/
theorem thirdTypeVector_accept :
    (∑ x, edgeVec (some (5 : Fin 6)) (complementUnitParent 5) x * thirdTypeVector x = 0) ∧
      (complementUnitLeftInverse 5 *ᵥ thirdTypeVector) 4 = 1 := by
  decide

/-- **The frame is placed** by the placement of `complementUnitFrame`. -/
theorem thirdTypeFrame_placed :
    LinearIndependent (ZMod 2) (columnNormal thirdTypeFrame complementUnitPlacement) := by
  have e : thirdTypeFrame = Function.update complementUnitFrame 4
      (Function.update (complementUnitFrame 4) (complementUnitPlacement 4 5) thirdTypeVector) :=
    funext fun i => funext fun k => funext fun d => thirdTypeFrame_apply i k d
  rw [e]
  exact complementUnitFrame_exchange_placed 4 5 thirdTypeVector thirdTypeVector_accept.1
    thirdTypeVector_accept.2

/-- The five rows are pairwise distinct as sets (decide site). -/
theorem thirdTypeFrame_rows_ne : ∀ i j : Fin 5, i ≠ j →
    ∃ k, ∀ k', thirdTypeFrame i k ≠ thirdTypeFrame j k' := by
  decide

/-- **The frame lies in the remainder of `R2' 5`**: rows `e` and `J - I`, five
pairwise distinct rows. -/
theorem remainderSix_thirdTypeFrame : RemainderSix thirdTypeFrame := by
  refine ⟨fun i => ?_, fun P hP π => not_blockTriangular_of_complementPair _ 1 0 rfl rfl P hP π,
    fun e P hP π => not_graded_of_complementPair _ 1 0 rfl rfl e P hP π, fun e b π h => ?_⟩
  · fin_cases i
    · exact linearIndependent_complementBasis ⟨3, rfl⟩
    · exact Pi.linearIndependent_single_one (Fin 6) (ZMod 2)
    · exact linearIndependent_allOnesRowAt 0
    · exact linearIndependent_allOnesRowAt 1
    · exact linearIndependent_thirdTypeRow
  · have hc : 1 < ((univ : Finset (Fin 2)).image e)ᶜ.card := by
      rw [card_compl, Fintype.card_fin]
      have := card_image_le (s := (univ : Finset (Fin 2))) (f := e)
      rw [card_univ, Fintype.card_fin] at this
      omega
    obtain ⟨j1, h1, j2, h2, h12⟩ := one_lt_card.1 hc
    have hout : ∀ j0, j0 ∈ ((univ : Finset (Fin 2)).image e)ᶜ → ∀ j, e j ≠ j0 :=
      fun j0 hj0 j hj => (mem_compl.1 hj0) (mem_image.2 ⟨j, mem_univ _, hj⟩)
    exact false_of_rows_eq_of_ne_range _ (thirdTypeFrame_rows_ne j1 j2 h12) b π
      (h j1 (hout j1 h1)) (h j2 (hout j2 h2))

/-- **No chain at row `4`**: a chain at row `4` uses the rows `J - I, e, uJ_0, uJ_1` of
`complementUnitFrame`. -/
theorem not_codimTwoChain_thirdTypeFrame_four : ¬ CodimTwoChain thirdTypeFrame 4 := fun hc =>
  not_codimTwoChain_complementUnitFrame_of_ne_zero 4 (by decide)
    (codimTwoChain_of_eq_off_row (fun i hi => by
      fin_cases i
      · rfl
      · rfl
      · rfl
      · rfl
      · exact absurd rfl hi) hc)

/-- **A frame with one vector of weight three beside the alphabet**: five pairwise distinct rows, in
the remainder of `R2' 5`, no chain at its row `4`, and placed by the third column
type. -/
theorem thirdTypeFrame_mem_placed :
    RemainderSix thirdTypeFrame ∧
      (∀ i j : Fin 5, i ≠ j → ∃ k, ∀ k', thirdTypeFrame i k ≠ thirdTypeFrame j k') ∧
      ¬ CodimTwoChain thirdTypeFrame 4 ∧
      LinearIndependent (ZMod 2) (columnNormal thirdTypeFrame complementUnitPlacement) :=
  ⟨remainderSix_thirdTypeFrame, thirdTypeFrame_rows_ne, not_codimTwoChain_thirdTypeFrame_four,
    thirdTypeFrame_placed⟩

end RotaBinary
