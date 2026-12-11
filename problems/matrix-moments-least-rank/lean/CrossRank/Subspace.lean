import Mathlib

/-! # Splitting an inner product space with two subspaces to avoid -/

set_option autoImplicit false

namespace CrossRank

open Module

theorem exists_notMem_two {V : Type*} [AddCommGroup V] [Module ℂ V] {U₁ U₂ : Submodule ℂ V}
    (h₁ : U₁ ≠ ⊤) (h₂ : U₂ ≠ ⊤) : ∃ v, v ∉ U₁ ∧ v ∉ U₂ := by
  obtain ⟨x, hx⟩ : ∃ x, x ∉ U₁ := by
    by_contra h
    push Not at h
    exact h₁ (Submodule.eq_top_iff'.2 h)
  obtain ⟨y, hy⟩ : ∃ y, y ∉ U₂ := by
    by_contra h
    push Not at h
    exact h₂ (Submodule.eq_top_iff'.2 h)
  by_cases hx2 : x ∈ U₂
  · by_cases hy1 : y ∈ U₁
    · exact ⟨x + y, fun h => hx ((Submodule.add_mem_iff_left _ hy1).1 h),
        fun h => hy ((Submodule.add_mem_iff_right _ hx2).1 h)⟩
    · exact ⟨y, hy1, hy⟩
  · exact ⟨x, hx, hx2⟩

theorem disjoint_span_of_notMem {V : Type*} [AddCommGroup V] [Module ℂ V] {U : Submodule ℂ V}
    {v : V} (hv : v ∉ U) : Disjoint U (Submodule.span ℂ {v}) := by
  have h0 : v ≠ 0 := fun h => hv (h ▸ U.zero_mem)
  exact (Submodule.disjoint_span_singleton' h0).2 hv

section

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

theorem finrank_sup_of_disjoint {U W : Submodule ℂ V} (h : Disjoint U W) :
    finrank ℂ ↥(U ⊔ W) = finrank ℂ U + finrank ℂ W := by
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq U W
  rw [h.eq_bot, finrank_bot] at h1
  omega

theorem finrank_sup_span {U : Submodule ℂ V} {v : V} (hv : v ∉ U) :
    finrank ℂ ↥(U ⊔ Submodule.span ℂ {v}) = finrank ℂ U + 1 := by
  have h0 : v ≠ 0 := fun h => hv (h ▸ U.zero_mem)
  rw [finrank_sup_of_disjoint (disjoint_span_of_notMem hv), finrank_span_singleton h0]

/-- Two subspaces of the same dimension have a common complement. -/
theorem exists_common_compl (d : ℕ) : ∀ U₁ U₂ : Submodule ℂ V,
    finrank ℂ U₁ + d = finrank ℂ V → finrank ℂ U₂ + d = finrank ℂ V →
      ∃ W, IsCompl U₁ W ∧ IsCompl U₂ W := by
  induction d with
  | zero =>
    intro U₁ U₂ h₁ h₂
    have e₁ : U₁ = ⊤ := Submodule.eq_top_of_finrank_eq h₁
    have e₂ : U₂ = ⊤ := Submodule.eq_top_of_finrank_eq h₂
    subst e₁ e₂
    exact ⟨⊥, isCompl_top_bot, isCompl_top_bot⟩
  | succ d ih =>
    intro U₁ U₂ h₁ h₂
    have n₁ : U₁ ≠ ⊤ := by
      rintro rfl
      rw [finrank_top] at h₁
      omega
    have n₂ : U₂ ≠ ⊤ := by
      rintro rfl
      rw [finrank_top] at h₂
      omega
    obtain ⟨v, hv₁, hv₂⟩ := exists_notMem_two n₁ n₂
    obtain ⟨W, hW₁, hW₂⟩ := ih (U₁ ⊔ Submodule.span ℂ {v}) (U₂ ⊔ Submodule.span ℂ {v})
      (by rw [finrank_sup_span hv₁]; omega) (by rw [finrank_sup_span hv₂]; omega)
    refine ⟨Submodule.span ℂ {v} ⊔ W, ⟨?_, ?_⟩, ?_, ?_⟩
    · exact (disjoint_span_of_notMem hv₁).disjoint_sup_right_of_disjoint_sup_left hW₁.disjoint
    · rw [codisjoint_iff, ← sup_assoc]
      exact hW₁.sup_eq_top
    · exact (disjoint_span_of_notMem hv₂).disjoint_sup_right_of_disjoint_sup_left hW₂.disjoint
    · rw [codisjoint_iff, ← sup_assoc]
      exact hW₂.sup_eq_top

/-- A subspace is contained in subspaces of all larger dimensions. -/
theorem exists_larger (U : Submodule ℂ V) (d : ℕ) (h : finrank ℂ U + d ≤ finrank ℂ V) :
    ∃ U', U ≤ U' ∧ finrank ℂ U' = finrank ℂ U + d := by
  induction d with
  | zero => exact ⟨U, le_rfl, rfl⟩
  | succ d ih =>
    obtain ⟨U', hU, hd⟩ := ih (by omega)
    have hne : U' ≠ ⊤ := by
      rintro rfl
      rw [finrank_top] at hd
      omega
    obtain ⟨v, hv, -⟩ := exists_notMem_two hne hne
    exact ⟨U' ⊔ Submodule.span ℂ {v}, hU.trans le_sup_left, by rw [finrank_sup_span hv]; omega⟩

end

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]

/-- A subspace contains subspaces of all smaller dimensions. -/
theorem exists_smaller (U : Submodule ℂ V) (d : ℕ) (h : d ≤ finrank ℂ U) :
    ∃ U', U' ≤ U ∧ finrank ℂ U' = d := by
  have h1 := U.finrank_add_finrank_orthogonal
  obtain ⟨W, hW, e⟩ := exists_larger Uᗮ (finrank ℂ U - d) (by omega)
  have h2 := W.finrank_add_finrank_orthogonal
  refine ⟨Wᗮ, ?_, by omega⟩
  have h3 := Submodule.orthogonal_le hW
  rwa [Submodule.orthogonal_orthogonal] at h3

/-- A complement of `M` in general position with respect to `L ≤ N`. -/
theorem exists_general_compl (M N L : Submodule ℂ V) (hLN : L ≤ N) :
    ∃ F, M ⊔ F = ⊤ ∧ finrank ℂ ↥(F ⊓ N) ≤ finrank ℂ ↥(F ⊓ L) +
      (finrank ℂ N + finrank ℂ ↥(M ⊓ L) - (finrank ℂ L + finrank ℂ M)) := by
  let D : Submodule ℂ V := (M ⊓ L)ᗮ ⊓ L
  have hD : finrank ℂ ↥(M ⊓ L) + finrank ℂ D = finrank ℂ L :=
    Submodule.finrank_add_inf_finrank_orthogonal inf_le_right
  have hDL : D ≤ L := inf_le_right
  have hMD : Disjoint M D := by
    rw [Submodule.disjoint_def]
    intro x hx hxD
    obtain ⟨ha, hb⟩ := Submodule.mem_inf.1 hxD
    exact inner_self_eq_zero.1
      ((Submodule.mem_orthogonal _ _).1 ha x (Submodule.mem_inf.2 ⟨hx, hb⟩))
  have hMDd := finrank_sup_of_disjoint hMD
  have hMDV := (M ⊔ D).finrank_le
  obtain ⟨U, hUd, hU⟩ : ∃ U : Submodule ℂ V, finrank ℂ U = finrank ℂ ↥(M ⊔ D) ∧
      (N ≤ U ∨ U ≤ N) := by
    rcases le_total (finrank ℂ N) (finrank ℂ ↥(M ⊔ D)) with h | h
    · obtain ⟨U, h1, h2⟩ := exists_larger N (finrank ℂ ↥(M ⊔ D) - finrank ℂ N) (by omega)
      exact ⟨U, by omega, Or.inl h1⟩
    · obtain ⟨U, h1, h2⟩ := exists_smaller N _ h
      exact ⟨U, h2, Or.inr h1⟩
  obtain ⟨W, hW1, hW2⟩ := exists_common_compl (finrank ℂ V - finrank ℂ ↥(M ⊔ D)) (M ⊔ D) U
    (by omega) (by omega)
  have hWd := Submodule.finrank_add_eq_of_isCompl hW1
  refine ⟨D ⊔ W, by rw [← sup_assoc]; exact hW1.sup_eq_top, ?_⟩
  have hDF : finrank ℂ D ≤ finrank ℂ ↥((D ⊔ W) ⊓ L) :=
    Submodule.finrank_mono (le_inf le_sup_left hDL)
  rcases hU with hU | hU
  · have h1 : (D ⊔ W) ⊓ N ≤ D := by
      refine (inf_le_inf_left _ hU).trans ?_
      rw [sup_inf_assoc_of_le W ((hDL.trans hLN).trans hU), inf_comm W U, hW2.inf_eq_bot,
        sup_bot_eq]
    have h2 := Submodule.finrank_mono h1
    omega
  · have h1 : (D ⊔ W) ⊔ N = ⊤ := by
      rw [eq_top_iff, ← hW2.sup_eq_top]
      exact sup_le (hU.trans le_sup_right) (le_sup_right.trans le_sup_left)
    have h2 := Submodule.finrank_sup_add_finrank_inf_eq (D ⊔ W) N
    rw [h1, finrank_top] at h2
    have h3 := finrank_sup_of_disjoint
      (hW1.disjoint.mono_left (le_sup_right : D ≤ M ⊔ D))
    omega

theorem finrank_map_add_inf_ker {V W : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup W] [Module ℂ W] (h : V →ₗ[ℂ] W) (U : Submodule ℂ V) :
    finrank ℂ (U.map h) + finrank ℂ ↥(U ⊓ LinearMap.ker h) = finrank ℂ U := by
  have h1 := (h.domRestrict U).finrank_range_add_finrank_ker
  have h2 : LinearMap.range (h.domRestrict U) = U.map h := by
    rw [LinearMap.domRestrict, LinearMap.range_comp, Submodule.range_subtype]
  have h3 : (LinearMap.ker (h.domRestrict U)).map U.subtype = U ⊓ LinearMap.ker h := by
    rw [LinearMap.domRestrict, LinearMap.ker_comp, Submodule.map_comap_subtype]
  rw [h2, ← Submodule.finrank_map_subtype_eq, h3] at h1
  exact h1

theorem finrank_sub_comap {V W : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup W] [Module ℂ W] (h : V →ₗ[ℂ] W) (U : Submodule ℂ V) (W' : Submodule ℂ W) :
    finrank ℂ U - finrank ℂ ↥(U ⊓ W'.comap h) =
      finrank ℂ (U.map h) - finrank ℂ ↥(U.map h ⊓ W') := by
  have h1 := finrank_map_add_inf_ker h U
  have h2 := finrank_map_add_inf_ker h (U ⊓ W'.comap h)
  have h3 : (U ⊓ W'.comap h).map h = U.map h ⊓ W' := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, hx.1, rfl⟩, hx.2⟩
    · rintro ⟨⟨x, hx, rfl⟩, hy⟩
      exact ⟨x, ⟨hx, hy⟩, rfl⟩
  have h4 : U ⊓ W'.comap h ⊓ LinearMap.ker h = U ⊓ LinearMap.ker h := by
    refine le_antisymm (inf_le_inf_right _ inf_le_left)
      (le_inf (le_inf inf_le_left ?_) inf_le_right)
    intro x hx
    have h5 : h x = 0 := (Submodule.mem_inf.1 hx).2
    rw [Submodule.mem_comap, h5]
    exact W'.zero_mem
  rw [h3, h4] at h2
  omega

/-- The rank of the inner product on two subspaces. -/
noncomputable def rankOn (U U' : Submodule ℂ V) : ℕ :=
  finrank ℂ U - finrank ℂ ↥(U ⊓ U'ᗮ)

/-- The excess of a pair of flags. -/
noncomputable def excessOf (N₁ L₁ N₂ L₂ : Submodule ℂ V) : ℕ :=
  (finrank ℂ N₁ + finrank ℂ N₂ + rankOn L₁ L₂) -
    (finrank ℂ V + rankOn N₁ L₂ + rankOn L₁ N₂)

/-- The excess by dimensions of intersections. -/
theorem excessOf_eq (N₁ L₁ N₂ L₂ : Submodule ℂ V) : excessOf N₁ L₁ N₂ L₂ =
    finrank ℂ ↥(N₁ ⊓ L₂ᗮ) + finrank ℂ ↥(L₁ ⊓ N₂ᗮ) -
      (finrank ℂ ↥(L₁ ⊓ L₂ᗮ) + finrank ℂ N₂ᗮ) := by
  have h1 := N₂.finrank_add_finrank_orthogonal
  have h2 : finrank ℂ ↥(N₁ ⊓ L₂ᗮ) ≤ finrank ℂ N₁ := Submodule.finrank_mono inf_le_left
  have h3 : finrank ℂ ↥(L₁ ⊓ N₂ᗮ) ≤ finrank ℂ L₁ := Submodule.finrank_mono inf_le_left
  have h4 : finrank ℂ ↥(L₁ ⊓ L₂ᗮ) ≤ finrank ℂ L₁ := Submodule.finrank_mono inf_le_left
  unfold excessOf rankOn
  omega

/-- **Lower bound.** Orthogonal subspaces that meet `N₁`, `N₂` only in `L₁`, `L₂`. -/
theorem finrank_pair_le {N₁ L₁ N₂ L₂ K W : Submodule ℂ V} (h₁ : L₁ ≤ N₁) (h₂ : L₂ ≤ N₂)
    (hKW : K ≤ Wᗮ) (hK : K ⊓ N₁ ≤ L₁) (hW : W ⊓ N₂ ≤ L₂) :
    finrank ℂ K + finrank ℂ W + excessOf N₁ L₁ N₂ L₂ ≤ finrank ℂ V := by
  rw [excessOf_eq]
  have e0 := W.finrank_add_finrank_orthogonal
  set F := Wᗮ with hF
  set G := L₂ᗮ with hG
  set M := N₂ᗮ with hM
  have hMG : M ≤ G := Submodule.orthogonal_le h₂
  have hGF : G ≤ F ⊔ M := by
    have h1 := Submodule.orthogonal_le hW
    rwa [← Submodule.orthogonal_orthogonal W, ← Submodule.orthogonal_orthogonal N₂,
      Submodule.inf_orthogonal, Submodule.orthogonal_orthogonal] at h1
  have e1 := Submodule.finrank_sup_add_finrank_inf_eq K (F ⊓ N₁)
  have e2 : finrank ℂ ↥(K ⊔ F ⊓ N₁) ≤ finrank ℂ F :=
    Submodule.finrank_mono (sup_le hKW inf_le_left)
  have e3 : finrank ℂ ↥(K ⊓ (F ⊓ N₁)) ≤ finrank ℂ ↥(F ⊓ L₁) := by
    refine Submodule.finrank_mono (le_inf (inf_le_left.trans hKW) ?_)
    exact (inf_le_inf_left _ inf_le_right).trans hK
  -- passage to `F ⊓ G`
  have e4 := Submodule.finrank_sup_add_finrank_inf_eq (F ⊓ G ⊓ N₁) (F ⊓ L₁)
  have e5 : finrank ℂ ↥(F ⊓ G ⊓ N₁ ⊔ F ⊓ L₁) ≤ finrank ℂ ↥(F ⊓ N₁) :=
    Submodule.finrank_mono (sup_le (inf_le_inf_right _ inf_le_left) (inf_le_inf_left _ h₁))
  have e6 : finrank ℂ ↥(F ⊓ G ⊓ N₁ ⊓ (F ⊓ L₁)) ≤ finrank ℂ ↥(F ⊓ G ⊓ L₁) :=
    Submodule.finrank_mono
      (le_inf (inf_le_left.trans inf_le_left) (inf_le_right.trans inf_le_right))
  -- `F ⊓ G` and `M` span `G`
  have e7 := Submodule.finrank_sup_add_finrank_inf_eq (F ⊓ G) M
  have e8 : finrank ℂ G ≤ finrank ℂ ↥(F ⊓ G ⊔ M) := by
    refine Submodule.finrank_mono ?_
    rw [sup_comm, ← sup_inf_assoc_of_le F hMG, sup_comm M F]
    exact le_inf hGF le_rfl
  -- inside `G`
  have e9 := Submodule.finrank_sup_add_finrank_inf_eq (F ⊓ G) (N₁ ⊓ G)
  have e10 : finrank ℂ ↥(F ⊓ G ⊔ N₁ ⊓ G) ≤ finrank ℂ G :=
    Submodule.finrank_mono (sup_le inf_le_right inf_le_right)
  have e11 : finrank ℂ ↥(F ⊓ G ⊓ (N₁ ⊓ G)) ≤ finrank ℂ ↥(F ⊓ G ⊓ N₁) :=
    Submodule.finrank_mono (inf_le_inf_left _ inf_le_left)
  have e12 := Submodule.finrank_sup_add_finrank_inf_eq (F ⊓ G ⊓ L₁) (L₁ ⊓ M)
  have e13 : finrank ℂ ↥(F ⊓ G ⊓ L₁ ⊔ L₁ ⊓ M) ≤ finrank ℂ ↥(L₁ ⊓ G) :=
    Submodule.finrank_mono (sup_le (le_inf inf_le_right (inf_le_left.trans inf_le_right))
      (inf_le_inf_left _ hMG))
  have e14 : finrank ℂ ↥(F ⊓ G ⊓ L₁ ⊓ (L₁ ⊓ M)) ≤ finrank ℂ ↥(F ⊓ G ⊓ M) :=
    Submodule.finrank_mono (inf_le_inf inf_le_left inf_le_right)
  have e15 : finrank ℂ K ≤ finrank ℂ F := Submodule.finrank_mono hKW
  omega

/-- **Upper bound.** -/
theorem exists_pair {N₁ L₁ N₂ L₂ : Submodule ℂ V} (h₁ : L₁ ≤ N₁) (h₂ : L₂ ≤ N₂) :
    ∃ K W : Submodule ℂ V, (∀ x ∈ K, ∀ y ∈ W, inner ℂ x y = 0) ∧ K ⊓ N₁ ≤ L₁ ∧ W ⊓ N₂ ≤ L₂ ∧
      finrank ℂ V ≤ finrank ℂ K + finrank ℂ W + excessOf N₁ L₁ N₂ L₂ := by
  obtain ⟨F₀, hF₀, hd⟩ := exists_general_compl N₂ᗮ (N₁ ⊓ L₂ᗮ) (L₁ ⊓ L₂ᗮ)
    (inf_le_inf_right _ h₁)
  have hMG : N₂ᗮ ≤ L₂ᗮ := Submodule.orthogonal_le h₂
  have hML : N₂ᗮ ⊓ (L₁ ⊓ L₂ᗮ) = L₁ ⊓ N₂ᗮ :=
    le_antisymm (le_inf (inf_le_right.trans inf_le_left) inf_le_left)
      (le_inf inf_le_right (inf_le_inf_left _ hMG))
  rw [hML] at hd
  let F : Submodule ℂ V := F₀ ⊓ L₂ᗮ
  have hFN : F₀ ⊓ (N₁ ⊓ L₂ᗮ) = F ⊓ N₁ := by
    simp only [F]
    rw [inf_assoc, inf_comm N₁]
  have hFL : F₀ ⊓ (L₁ ⊓ L₂ᗮ) = F ⊓ L₁ := by
    simp only [F]
    rw [inf_assoc, inf_comm L₁]
  rw [hFN, hFL] at hd
  have he := excessOf_eq N₁ L₁ N₂ L₂
  let D : Submodule ℂ V := (F ⊓ L₁)ᗮ ⊓ (F ⊓ N₁)
  have hD : finrank ℂ ↥(F ⊓ L₁) + finrank ℂ D = finrank ℂ ↥(F ⊓ N₁) :=
    Submodule.finrank_add_inf_finrank_orthogonal (inf_le_inf_left _ h₁)
  have hK : finrank ℂ D + finrank ℂ ↥(Dᗮ ⊓ F) = finrank ℂ F :=
    Submodule.finrank_add_inf_finrank_orthogonal (inf_le_right.trans inf_le_left)
  have hFo := F.finrank_add_finrank_orthogonal
  refine ⟨Dᗮ ⊓ F, Fᗮ, ?_, ?_, ?_, by omega⟩
  · intro x hx y hy
    exact (Submodule.mem_orthogonal _ _).1 hy x (Submodule.mem_inf.1 hx).2
  · intro x hx
    obtain ⟨hxK, hxN⟩ := Submodule.mem_inf.1 hx
    obtain ⟨hxD, hxF⟩ := Submodule.mem_inf.1 hxK
    obtain ⟨y, hy, z, hz, rfl⟩ := (F ⊓ L₁).exists_add_mem_mem_orthogonal x
    have hzD : z ∈ D := by
      refine Submodule.mem_inf.2 ⟨hz, ?_⟩
      have h1 := Submodule.sub_mem _ (Submodule.mem_inf.2 ⟨hxF, hxN⟩)
        (inf_le_inf_left F h₁ hy)
      rwa [add_sub_cancel_left] at h1
    have h1 := (Submodule.mem_orthogonal _ _).1 hxD z hzD
    rw [inner_add_right, (Submodule.mem_orthogonal' _ _).1 hz y hy, zero_add] at h1
    rw [inner_self_eq_zero.1 h1, add_zero]
    exact (Submodule.mem_inf.1 hy).2
  · have h1 : Fᗮ ⊓ N₂ = (F ⊔ N₂ᗮ)ᗮ := by
      rw [← Submodule.inf_orthogonal, Submodule.orthogonal_orthogonal]
    have h2 : F ⊔ N₂ᗮ = L₂ᗮ := by
      simp only [F]
      rw [sup_comm, ← sup_inf_assoc_of_le _ hMG, hF₀, top_inf_eq]
    rw [h1, h2, Submodule.orthogonal_orthogonal]

/-- **Splitting.** The identity is the sum of two squares of operators of small ranks whose kernels
meet the subspaces `N₁`, `N₂` only in `L₁`, `L₂`. -/
theorem exists_split {N₁ L₁ N₂ L₂ : Submodule ℂ V} (h₁ : L₁ ≤ N₁) (h₂ : L₂ ≤ N₂) :
    ∃ S T : V →ₗ[ℂ] V, (∀ x y, inner ℂ (S x) (S y) + inner ℂ (T x) (T y) = inner ℂ x y) ∧
      (∀ x ∈ N₁, S x = 0 → x ∈ L₁) ∧ (∀ x ∈ N₂, T x = 0 → x ∈ L₂) ∧
      finrank ℂ (LinearMap.range S) + finrank ℂ (LinearMap.range T) ≤
        finrank ℂ V + excessOf N₁ L₁ N₂ L₂ := by
  obtain ⟨K, W, hKW, hK, hW, hdim⟩ := exists_pair h₁ h₂
  let η : ℂ := ((Real.sqrt 2)⁻¹ : ℝ)
  have hh : η * η = 1 / 2 := by
    simp only [η]
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have hhc : (starRingEnd ℂ) η = η := Complex.conj_ofReal _
  have hh0 : η ≠ 0 := by
    intro h0
    rw [h0] at hh
    norm_num at hh
  let P : V →ₗ[ℂ] V := K.starProjection.toLinearMap
  let Q : V →ₗ[ℂ] V := W.starProjection.toLinearMap
  have hPm : ∀ x, P x ∈ K := fun x => Submodule.starProjection_apply_mem _ _
  have hQm : ∀ x, Q x ∈ W := fun x => Submodule.starProjection_apply_mem _ _
  have hPs : ∀ x y, inner ℂ (P x) y = inner ℂ x (P y) := fun x y =>
    Submodule.inner_starProjection_left_eq_right K x y
  have hQs : ∀ x y, inner ℂ (Q x) y = inner ℂ x (Q y) := fun x y =>
    Submodule.inner_starProjection_left_eq_right W x y
  have hPK : ∀ x ∈ K, P x = x := fun x hx => Submodule.starProjection_eq_self_iff.2 hx
  have hQW : ∀ x ∈ W, Q x = x := fun x hx => Submodule.starProjection_eq_self_iff.2 hx
  have hPW : ∀ x ∈ W, P x = 0 := by
    intro x hx
    refine ext_inner_right ℂ fun y => ?_
    rw [hPs, inner_zero_left, ← inner_conj_symm, hKW _ (hPm y) _ hx, map_zero]
  have hQK : ∀ x ∈ K, Q x = 0 := by
    intro x hx
    refine ext_inner_right ℂ fun y => ?_
    rw [hQs, inner_zero_left, hKW _ hx _ (hQm y)]
  have hPP : ∀ x, P (P x) = P x := fun x => hPK _ (hPm x)
  have hQQ : ∀ x, Q (Q x) = Q x := fun x => hQW _ (hQm x)
  have hPQ : ∀ x, P (Q x) = 0 := fun x => hPW _ (hQm x)
  have hQP : ∀ x, Q (P x) = 0 := fun x => hQK _ (hPm x)
  let S : V →ₗ[ℂ] V := Q + η • (LinearMap.id - P - Q)
  let T : V →ₗ[ℂ] V := P + η • (LinearMap.id - P - Q)
  have hSx : ∀ x, S x = Q x + η • (x - P x - Q x) := fun _ => rfl
  have hTx : ∀ x, T x = P x + η • (x - P x - Q x) := fun _ => rfl
  have hrank : ∀ (F : V →ₗ[ℂ] V) (U : Submodule ℂ V), (∀ x ∈ U, F x = 0) →
      finrank ℂ (LinearMap.range F) + finrank ℂ U ≤ finrank ℂ V := by
    intro F U hF
    have h1 := F.finrank_range_add_finrank_ker
    have h2 : finrank ℂ U ≤ finrank ℂ (LinearMap.ker F) :=
      Submodule.finrank_mono fun x hx => LinearMap.mem_ker.2 (hF x hx)
    omega
  refine ⟨S, T, ?_, ?_, ?_, ?_⟩
  · intro x y
    rw [hSx, hSx, hTx, hTx]
    simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right, inner_smul_left,
      inner_smul_right, hPs, hQs, hPP, hQQ, hPQ, hQP, inner_zero_right, hhc]
    linear_combination (2 * inner ℂ x y - 2 * inner ℂ x (P y) - 2 * inner ℂ x (Q y)) * hh
  · intro x hx hS
    rw [hSx] at hS
    have h1 : Q (Q x + η • (x - P x - Q x)) = 0 := by rw [hS, map_zero]
    rw [map_add, map_smul, map_sub, map_sub, hQQ, hQP, sub_zero, sub_self, smul_zero,
      add_zero] at h1
    rw [h1, zero_add, sub_zero] at hS
    have h2 := sub_eq_zero.1 ((smul_eq_zero.1 hS).resolve_left hh0)
    exact hK (Submodule.mem_inf.2 ⟨h2 ▸ hPm x, hx⟩)
  · intro x hx hT
    rw [hTx] at hT
    have h1 : P (P x + η • (x - P x - Q x)) = 0 := by rw [hT, map_zero]
    rw [map_add, map_smul, map_sub, map_sub, hPP, hPQ, sub_self, sub_zero, smul_zero,
      add_zero] at h1
    rw [h1, zero_add, sub_zero] at hT
    have h2 := sub_eq_zero.1 ((smul_eq_zero.1 hT).resolve_left hh0)
    exact hW (Submodule.mem_inf.2 ⟨h2 ▸ hQm x, hx⟩)
  · have h1 := hrank S K fun x hx => by
      rw [hSx, hPK x hx, hQK x hx, sub_self, sub_zero, smul_zero, add_zero]
    have h2 := hrank T W fun x hx => by
      rw [hTx, hPW x hx, hQW x hx, sub_zero, sub_self, smul_zero, add_zero]
    omega

end CrossRank
