import TriangularPaving.Signs

set_option autoImplicit false

/-!
# Colouring of the coordinates

A strictly triangular matrix `A` which is injective on a subspace `V`: the coordinates can be split
into two sets such that no nonzero `x ∈ V` has both `x` and `A x` supported in one of them.
-/

namespace TriangularPaving

open Finset Matrix

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [LinearOrder ι]

/-- The leading indices of the vectors of `V`. -/
noncomputable def pivots (V : Submodule K (ι → K)) : Finset ι :=
  open Classical in univ.filter fun i => ∃ x ∈ V, x i = 1 ∧ ∀ l < i, x l = 0

theorem mem_pivots {V : Submodule K (ι → K)} {i : ι} :
    i ∈ pivots V ↔ ∃ x ∈ V, x i = 1 ∧ ∀ l < i, x l = 0 := by
  simp [pivots]

theorem eq_zero_of_pivots {V : Submodule K (ι → K)} {x : ι → K} (hx : x ∈ V)
    (h : ∀ i ∈ pivots V, x i = 0) : x = 0 := by
  classical
  by_contra hne
  have hs : (univ.filter fun i => x i ≠ 0).Nonempty := by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty] at hemp
    refine hne (funext fun i => ?_)
    by_contra hi
    have : i ∈ univ.filter fun i => x i ≠ 0 := mem_filter.2 ⟨mem_univ i, hi⟩
    rw [hemp] at this
    exact notMem_empty i this
  obtain ⟨i, hi, hmin⟩ := exists_min_image _ id hs
  have hi0 : x i ≠ 0 := (mem_filter.1 hi).2
  refine hi0 (h i (mem_pivots.2 ⟨(x i)⁻¹ • x, V.smul_mem _ hx, ?_, fun l hl => ?_⟩))
  · simp [hi0]
  · have : x l = 0 := by
      by_contra hl0
      exact absurd (hmin l (mem_filter.2 ⟨mem_univ l, hl0⟩)) (not_le.2 hl)
    simp [this]

/-- The reduced echelon basis. -/
theorem exists_echelon (V : Submodule K (ι → K)) (i : ι) : i ∈ pivots V →
    ∃ y ∈ V, y i = 1 ∧ (∀ l < i, y l = 0) ∧ ∀ l ∈ pivots V, l ≠ i → y l = 0 := by
  classical
  induction i using WellFoundedGT.induction with
  | ind i ih =>
    intro hi
    obtain ⟨x, hx, hxi, hxl⟩ := mem_pivots.1 hi
    choose! y hyV hy1 hylt hyp using ih
    set F := (pivots V).filter fun j => i < j with hF
    have hmem : ∀ j ∈ F, i < j ∧ j ∈ pivots V := fun j hj =>
      ⟨(mem_filter.1 hj).2, (mem_filter.1 hj).1⟩
    refine ⟨x - ∑ j ∈ F, x j • y j, V.sub_mem hx (V.sum_mem fun j hj =>
      V.smul_mem _ (hyV j (hmem j hj).1 (hmem j hj).2)), ?_, fun l hl => ?_, fun l hl hne => ?_⟩
    · rw [Pi.sub_apply, Finset.sum_apply, sum_eq_zero fun j hj => ?_, sub_zero, hxi]
      rw [Pi.smul_apply, hylt j (hmem j hj).1 (hmem j hj).2 i (hmem j hj).1, smul_zero]
    · rw [Pi.sub_apply, Finset.sum_apply, sum_eq_zero fun j hj => ?_, sub_zero, hxl l hl]
      rw [Pi.smul_apply, hylt j (hmem j hj).1 (hmem j hj).2 l (hl.trans (hmem j hj).1), smul_zero]
    · rw [Pi.sub_apply, Finset.sum_apply]
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · rw [sum_eq_zero fun j hj => ?_, sub_zero, hxl l hlt]
        rw [Pi.smul_apply, hylt j (hmem j hj).1 (hmem j hj).2 l (hlt.trans (hmem j hj).1),
          smul_zero]
      · have hlF : l ∈ F := mem_filter.2 ⟨hl, hlt⟩
        rw [sum_eq_single_of_mem l hlF fun j hj hjl => ?_, Pi.smul_apply,
          hy1 l hlt hl, smul_eq_mul, mul_one, sub_self]
        rw [Pi.smul_apply, hyp j (hmem j hj).1 (hmem j hj).2 l hl hjl.symm, smul_zero]

omit [Fintype ι] [LinearOrder ι] in
/-- Independent columns have a nonzero minor. -/
theorem exists_rows {P : Type*} [Fintype P] [DecidableEq P] (W : Matrix ι P K)
    (hW : ∀ c : P → K, W *ᵥ c = 0 → c = 0) :
    ∃ ρ : P → ι, (Matrix.of fun r i => W (ρ r) i).det ≠ 0 := by
  obtain ⟨κ, a, -, hspan, hli⟩ := exists_linearIndependent' K fun j => W j
  have htop : Submodule.span K (Set.range fun j => W j) = ⊤ := by
    by_contra hne
    obtain ⟨φ, hφ0, hφ⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hne)
    set c : P → K := fun i => φ (Pi.single i 1) with hc
    have hval : ∀ v : P → K, φ v = ∑ i, v i * c i := fun v => by
      conv_lhs => rw [← Finset.univ_sum_single v]
      rw [map_sum]
      refine sum_congr rfl fun i _ => ?_
      have : (Pi.single i (v i) : P → K) = v i • Pi.single i 1 := by
        rw [← Pi.single_smul, smul_eq_mul, mul_one]
      rw [this, map_smul, smul_eq_mul]
    have hc0 : c = 0 := hW c (funext fun j => by
      have : W j ∈ Submodule.span K (Set.range fun j => W j) := Submodule.subset_span ⟨j, rfl⟩
      have h1 : φ (W j) = 0 := hφ this
      rw [hval] at h1
      exact h1)
    refine hφ0 (LinearMap.ext fun v => ?_)
    rw [hval, hc0]
    simp
  have hbasis : ⊤ ≤ Submodule.span K (Set.range ((fun j => W j) ∘ a)) := by rw [hspan, htop]
  let e : P ≃ κ := (Pi.basisFun K P).indexEquiv (Module.Basis.mk hli hbasis)
  refine ⟨fun r => a (e r), ?_⟩
  have hli' : LinearIndependent K fun r : P => W (a (e r)) := hli.comp e e.injective
  have hunit : IsUnit (Matrix.of fun r i => W (a (e r)) i) :=
    Matrix.linearIndependent_rows_iff_isUnit.1 hli'
  exact ((Matrix.isUnit_iff_isUnit_det _).1 hunit).ne_zero

/-- **The colouring.** -/
theorem exists_coloring [NeZero (2 : K)] (A : Matrix ι ι K) (hA : ∀ i j, i ≤ j → A i j = 0)
    (V : Submodule K (ι → K)) (hV : ∀ x ∈ V, A *ᵥ x = 0 → x = 0) :
    ∃ S : Finset ι, ∀ x ∈ V,
      ((∀ i, i ∉ S → x i = 0 ∧ (A *ᵥ x) i = 0) → x = 0) ∧
      ((∀ i ∈ S, x i = 0 ∧ (A *ᵥ x) i = 0) → x = 0) := by
  classical
  choose! y hyV hy1 hylt hyp using fun i => exists_echelon V i
  let P : Type _ := {i // i ∈ pivots V}
  have hexp : ∀ x ∈ V, x = ∑ i : P, x i • y i := fun x hx => by
    rw [← sub_eq_zero]
    refine eq_zero_of_pivots (V.sub_mem hx (V.sum_mem fun i _ =>
      V.smul_mem _ (hyV i i.2))) fun l hl => ?_
    rw [Pi.sub_apply, Finset.sum_apply, sum_eq_single (⟨l, hl⟩ : P)]
    · rw [Pi.smul_apply, hy1 l hl, smul_eq_mul, mul_one, sub_self]
    · intro i _ hi
      rw [Pi.smul_apply, hyp i i.2 l hl (fun h => hi (Subtype.ext h.symm)), smul_zero]
    · exact fun h => absurd (mem_univ _) h
  let W : Matrix ι P K := Matrix.of fun j i => (A *ᵥ y i) j
  have hWmul : ∀ (c : P → K), W *ᵥ c = A *ᵥ ∑ i : P, c i • y i := fun c => by
    ext j
    rw [mulVec_sum, Finset.sum_apply]
    simp only [mulVec, dotProduct, W, of_apply]
    refine sum_congr rfl fun i _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul, sum_mul]
    exact sum_congr rfl fun l _ => by ring
  have hWinj : ∀ c : P → K, W *ᵥ c = 0 → c = 0 := fun c hc => by
    rw [hWmul] at hc
    have h0 := hV _ (V.sum_mem fun i _ => V.smul_mem (c i) (hyV i i.2)) hc
    ext i
    have h1 := congrFun h0 (i : ι)
    rw [Finset.sum_apply, sum_eq_single i] at h1
    · rwa [Pi.smul_apply, hy1 i i.2, smul_eq_mul, mul_one] at h1
    · intro l _ hl
      rw [Pi.smul_apply, hyp l l.2 i i.2 (fun h => hl (Subtype.ext h.symm)), smul_zero]
    · exact fun h => absurd (mem_univ _) h
  obtain ⟨ρ, hρ⟩ := exists_rows W hWinj
  obtain ⟨ε, hε⟩ := exists_signs (p := fun i : P => (i : ι)) Subtype.val_injective ρ
    (Matrix.of fun r i => W (ρ r) i) hρ fun r i hri => by
      change (A *ᵥ y i) (ρ r) = 0
      rw [mulVec, dotProduct]
      refine sum_eq_zero fun l _ => ?_
      rcases lt_or_ge l (ρ r) with hl | hl
      · rw [hylt i i.2 l (hl.trans_le hri), mul_zero]
      · rw [hA _ _ hl, zero_mul]
  -- a vector with `ε x = δ x` and `ε (A x) = δ (A x)` vanishes
  have key : ∀ x ∈ V, ∀ δ : K, (∀ i, sgn ε i * x i = δ * x i) →
      (∀ i, sgn ε i * (A *ᵥ x) i = δ * (A *ᵥ x) i) → x = 0 := fun x hx δ h1 h2 => by
    set c : P → K := fun i => x i with hc
    have hAx : ∀ j, (A *ᵥ x) j = ∑ i : P, W j i * c i := fun j => by
      conv_lhs => rw [hexp x hx]
      rw [← hWmul]
      rfl
    have h3 : (Matrix.of fun r i => (Matrix.of fun r i => W (ρ r) i) r i *
        ((sgn ε (i : ι) : K) - sgn ε (ρ r))) *ᵥ c = 0 := by
      ext r
      simp only [mulVec, dotProduct, of_apply, Pi.zero_apply]
      have h4 : ∀ i : P, W (ρ r) i * ((sgn ε (i : ι) : K) - sgn ε (ρ r)) * c i =
          (δ - sgn ε (ρ r)) * (W (ρ r) i * c i) := fun i => by
        have := h1 i
        rw [hc]
        linear_combination W (ρ r) i * this
      rw [sum_congr rfl fun i _ => h4 i, ← mul_sum, ← hAx]
      linear_combination -(h2 (ρ r))
    have h5 : c = 0 := eq_zero_of_mulVec_eq_zero hε h3
    exact eq_zero_of_pivots hx fun i hi => congrFun h5 ⟨i, hi⟩
  refine ⟨univ.filter fun i => ε i = 1, fun x hx => ⟨fun h => ?_, fun h => ?_⟩⟩
  · refine key x hx 1 (fun i => ?_) fun i => ?_
    · by_cases hi : ε i = 1
      · simp [sgn, hi]
      · rw [(h i (by simp [hi])).1, mul_zero, mul_zero]
    · by_cases hi : ε i = 1
      · simp [sgn, hi]
      · rw [(h i (by simp [hi])).2, mul_zero, mul_zero]
  · refine key x hx (-1) (fun i => ?_) fun i => ?_
    · by_cases hi : ε i = 1
      · rw [(h i (by simp [hi])).1, mul_zero, mul_zero]
      · have := (Int.units_eq_one_or (ε i)).resolve_left hi
        simp [sgn, this]
    · by_cases hi : ε i = 1
      · rw [(h i (by simp [hi])).2, mul_zero, mul_zero]
      · have := (Int.units_eq_one_or (ε i)).resolve_left hi
        simp [sgn, this]

end TriangularPaving
