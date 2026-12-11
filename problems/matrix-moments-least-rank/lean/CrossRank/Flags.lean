import CrossRank.Gram

/-! # The excess in terms of the rest components -/

set_option autoImplicit false

namespace CrossRank

open Matrix Module
open scoped ComplexOrder

variable {q k : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E]

/-- The span of the rest components of the columns of `1`. -/
noncomputable def restSpace (col : Mon k × Fin q → E) : Submodule ℂ E :=
  Submodule.span ℂ (Set.range (rest (colOne col) (colX col) (colY col)))

/-- The rest components. -/
noncomputable def restVec (col : Mon k × Fin q → E) (p : Fin q) : restSpace col :=
  ⟨rest (colOne col) (colX col) (colY col) p, Submodule.subset_span ⟨p, rfl⟩⟩

theorem rest_split (col : Mon k × Fin q → E) (p : Fin q) : colOne col p =
    along (colOne col) (colX col) p + (along (colOne col) (colY col) p + restVec col p) := by
  change _ = _ + (_ + rest (colOne col) (colX col) (colY col) p)
  simp only [rest]
  abel

theorem rest_split' (col : Mon k × Fin q → E) (p : Fin q) : colOne col p =
    along (colOne col) (colY col) p + (along (colOne col) (colX col) p + restVec col p) := by
  rw [add_left_comm]
  exact rest_split col p

theorem orthogonal_restSpace {col : Mon k × Fin q → E} {W : Submodule ℂ E}
    (hW : ∀ x ∈ W, ∀ p, inner ℂ x (rest (colOne col) (colX col) (colY col) p) = 0) :
    ∀ x ∈ W, ∀ y ∈ restSpace col, inner ℂ x y = 0 := by
  intro x hx y hy
  have h1 : restSpace col ≤ (Submodule.span ℂ {x})ᗮ := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨p, rfl⟩
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.2 (hW x hx p)
  exact Submodule.mem_orthogonal_singleton_iff_inner_right.1 (h1 hy)

/-- The rest components of the kernel of the shifted matrix. -/
noncomputable def flagN (col : Mon k × Fin q → E) (a : ℕ → Matrix (Fin q) (Fin q) ℂ) :
    Submodule ℂ (restSpace col) :=
  (kerShifted k a).map (headMap (restVec col))

/-- The rest components of the common kernel. -/
noncomputable def flagL (col : Mon k × Fin q → E) (a : ℕ → Matrix (Fin q) (Fin q) ℂ) :
    Submodule ℂ (restSpace col) :=
  (kerBoth k a).map (headMap (restVec col))

theorem flagL_le (col : Mon k × Fin q → E) (a : ℕ → Matrix (Fin q) (Fin q) ℂ) :
    flagL col a ≤ flagN col a := Submodule.map_mono inf_le_left

section

variable {S₀ : Matrix (Fin q) (Fin q) ℂ} {a b : ℕ → Matrix (Fin q) (Fin q) ℂ}
  {col : Mon k × Fin q → E}
  (hcol : ∀ s s', inner ℂ (col s) (col s') = momentMatrix k S₀ a b s s')
include hcol

omit [FiniteDimensional ℂ E] in
theorem colX_colY (i : Fin k) (p : Fin q) (j : Fin k) (r : Fin q) :
    inner ℂ (colX col i p) (colY col j r) = 0 := hcol _ _

omit [FiniteDimensional ℂ E] in
theorem colY_colX (i : Fin k) (p : Fin q) (j : Fin k) (r : Fin q) :
    inner ℂ (colY col i p) (colX col j r) = 0 := hcol _ _

theorem axisX_rest : ∀ x ∈ axis (colX col), ∀ y ∈ restSpace col, inner ℂ x y = 0 :=
  orthogonal_restSpace fun _ hx p => inner_rest _ (colX_colY hcol) p hx

theorem axisY_rest : ∀ x ∈ axis (colY col), ∀ y ∈ restSpace col, inner ℂ x y = 0 := by
  refine orthogonal_restSpace fun x hx p => ?_
  have hrest : rest (colOne col) (colX col) (colY col) p =
      rest (colOne col) (colY col) (colX col) p := by
    simp only [rest]
    abel
  rw [hrest]
  exact inner_rest _ (colY_colX hcol) p hx

theorem nullX_eq : nullX k S₀ a b = kerShifted k a ⊓ LinearMap.ker (headMap (restVec col)) := by
  ext g
  rw [mem_nullX hcol, Submodule.mem_inf]
  exact and_congr_right fun hg => lineSum_mem_iff (axisY_rest hcol) (rest_split col)
    (fun _ _ _ => hcol _ _) (fun _ _ _ _ => hcol _ _) hg

theorem nullY_eq : nullY k S₀ a b = kerShifted k b ⊓ LinearMap.ker (headMap (restVec col)) := by
  ext g
  rw [mem_nullY hcol, Submodule.mem_inf]
  exact and_congr_right fun hg => lineSum_mem_iff (axisX_rest hcol) (rest_split' col)
    (fun _ _ _ => hcol _ _) (fun _ _ _ _ => hcol _ _) hg

theorem dimX_eq : dimX k S₀ a b = finrank ℂ (flagN col a) := by
  have h := finrank_map_add_inf_ker (headMap (restVec col)) (kerShifted k a)
  rw [dimX, nullX_eq hcol, flagN]
  omega

theorem dimY_eq : dimY k S₀ a b = finrank ℂ (flagN col b) := by
  have h := finrank_map_add_inf_ker (headMap (restVec col)) (kerShifted k b)
  rw [dimY, nullY_eq hcol, flagN]
  omega

theorem pairing_eq {g g' : Fin k × Fin q → ℂ} (hg : g ∈ kerShifted k a)
    (hg' : g' ∈ kerShifted k b) : pairing k S₀ a b g g' =
      inner ℂ (headMap (restVec col) g) (headMap (restVec col) g') := by
  rw [pairing, ← inner_comb hcol, comb_polyX, comb_polyY]
  exact inner_lineSum_lineSum (colX_colY hcol) (axisX_rest hcol) (axisY_rest hcol) (rest_split col)
    (rest_split' col) (fun _ _ _ => hcol _ _) (fun _ _ _ _ => hcol _ _) (fun _ _ _ => hcol _ _)
    (fun _ _ _ _ => hcol _ _) hg hg'

theorem rho_eq {U U' : Submodule ℂ (Fin k × Fin q → ℂ)} (hU : U ≤ kerShifted k a)
    (hU' : U' ≤ kerShifted k b) : rho k S₀ a b U U' =
      rankOn (U.map (headMap (restVec col))) (U'.map (headMap (restVec col))) := by
  have h : perpPart k S₀ a b U U' =
      U ⊓ (U'.map (headMap (restVec col)))ᗮ.comap (headMap (restVec col)) := by
    ext g
    refine and_congr_right fun hg => ?_
    change _ ↔ headMap (restVec col) g ∈ (U'.map (headMap (restVec col)))ᗮ
    rw [Submodule.mem_orthogonal']
    constructor
    · rintro h _ ⟨g', hg', rfl⟩
      rw [← pairing_eq hcol (hU hg) (hU' hg')]
      exact h g' hg'
    · intro h g' hg'
      rw [pairing_eq hcol (hU hg) (hU' hg')]
      exact h _ ⟨g', hg', rfl⟩
  rw [rho, h, rankOn]
  exact finrank_sub_comap _ _ _

omit hcol in
theorem range_comb : LinearMap.range (comb col) =
    axis (colX col) ⊔ axis (colY col) ⊔ restSpace col := by
  have hX : axis (colX col) ≤ LinearMap.range (comb col) := by
    rw [← range_high]
    rintro _ ⟨g, rfl⟩
    exact ⟨_, comb_onlyX col g⟩
  have hY : axis (colY col) ≤ LinearMap.range (comb col) := by
    rw [← range_high]
    rintro _ ⟨g, rfl⟩
    exact ⟨_, comb_onlyY col g⟩
  have hcolr : ∀ s, col s ∈ LinearMap.range (comb col) := fun s => by
    rw [Fintype.range_linearCombination]
    exact Submodule.subset_span ⟨s, rfl⟩
  refine le_antisymm ?_ (sup_le (sup_le hX hY) ?_)
  · rw [Fintype.range_linearCombination]
    refine Submodule.span_le.2 ?_
    rintro _ ⟨⟨s, p⟩, rfl⟩
    rcases s with ⟨⟩ | i | i
    · change colOne col p ∈ _
      rw [rest_split col p]
      exact Submodule.add_mem _
        (Submodule.mem_sup_left (Submodule.mem_sup_left (along_mem _ _ p)))
        (Submodule.add_mem _ (Submodule.mem_sup_left (Submodule.mem_sup_right (along_mem _ _ p)))
          (Submodule.mem_sup_right (restVec col p).2))
    · exact Submodule.mem_sup_left (Submodule.mem_sup_left (mem_axis (colX col) i p))
    · exact Submodule.mem_sup_left (Submodule.mem_sup_right (mem_axis (colY col) i p))
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨p, rfl⟩
    exact Submodule.sub_mem _ (Submodule.sub_mem _ (hcolr _) (hX (along_mem _ _ p)))
      (hY (along_mem _ _ p))

omit [FiniteDimensional ℂ E] in
theorem ker_comb : LinearMap.ker (comb col) =
    LinearMap.ker (momentMatrix k S₀ a b).mulVecLin := by
  ext f
  exact comb_eq_zero hcol f

theorem rank_moment : (momentMatrix k S₀ a b).rank =
    finrank ℂ (axis (colX col)) + finrank ℂ (axis (colY col)) + finrank ℂ (restSpace col) := by
  have h1 := (comb col).finrank_range_add_finrank_ker
  have h2 := (momentMatrix k S₀ a b).mulVecLin.finrank_range_add_finrank_ker
  change (momentMatrix k S₀ a b).rank + _ = _ at h2
  have hXY : axis (colX col) ⟂ axis (colY col) := Submodule.isOrtho_iff_inner_eq.2
    fun x hx y hy => axis_orthogonal (colX_colY hcol) hx hy
  have hXR : axis (colX col) ⟂ restSpace col := Submodule.isOrtho_iff_inner_eq.2 (axisX_rest hcol)
  have hYR : axis (colY col) ⟂ restSpace col := Submodule.isOrtho_iff_inner_eq.2 (axisY_rest hcol)
  rw [range_comb, finrank_sup_of_disjoint (Submodule.isOrtho_sup_left.2 ⟨hXR, hYR⟩).disjoint,
    finrank_sup_of_disjoint hXY.disjoint, ker_comb hcol] at h1
  omega

omit [FiniteDimensional ℂ E] in
theorem rank_coreX : (core k a).rank = finrank ℂ (axis (colX col)) :=
  rank_core fun _ _ _ _ => hcol _ _

omit [FiniteDimensional ℂ E] in
theorem rank_coreY : (core k b).rank = finrank ℂ (axis (colY col)) :=
  rank_core fun _ _ _ _ => hcol _ _

/-- The excess of the statement is the excess of the flags of rest components. -/
theorem excess_eq : excess k S₀ a b =
    excessOf (flagN col a) (flagL col a) (flagN col b) (flagL col b) := by
  have h : (momentMatrix k S₀ a b).rank - (core k a).rank - (core k b).rank =
      finrank ℂ (restSpace col) := by
    rw [rank_moment hcol, rank_coreX hcol, rank_coreY hcol]
    omega
  rw [excess, excessOf, h, dimX_eq hcol, dimY_eq hcol,
    rho_eq hcol (U := kerBoth k a) (U' := kerBoth k b) inf_le_left inf_le_left,
    rho_eq hcol (U' := kerBoth k b) le_rfl inf_le_left,
    rho_eq hcol (U := kerBoth k a) inf_le_left le_rfl]
  rfl

end

end CrossRank
