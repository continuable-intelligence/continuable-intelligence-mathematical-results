import Mathlib

/-! # Splitting an inner product space with two subspaces to avoid -/

set_option autoImplicit false

namespace CrossMoments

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

/-- Orthogonal subspaces that avoid two given subspaces, with a large sum of dimensions. -/
theorem exists_orthogonal_pair (N₁ N₂ : Submodule ℂ V) :
    ∃ K W : Submodule ℂ V, (∀ x ∈ K, ∀ y ∈ W, inner ℂ x y = 0) ∧ (∀ x ∈ N₁, x ∈ K → x = 0) ∧
      (∀ x ∈ N₂, x ∈ W → x = 0) ∧
      2 * finrank ℂ V ≤ finrank ℂ K + finrank ℂ W +
        max (finrank ℂ V) (finrank ℂ N₁ + finrank ℂ N₂) := by
  have h₁ := N₁.finrank_add_finrank_orthogonal
  have h₂ := N₂.finrank_le
  set d := max (finrank ℂ N₂) (finrank ℂ N₁ᗮ) with hd
  have hdV : d ≤ finrank ℂ V := max_le h₂ (Submodule.finrank_le _)
  have hd1 : finrank ℂ N₂ ≤ d := le_max_left _ _
  have hd2 : finrank ℂ N₁ᗮ ≤ d := le_max_right _ _
  obtain ⟨U₂, hU₂, e₂⟩ := exists_larger N₂ (d - finrank ℂ N₂) (by omega)
  obtain ⟨U₁, hU₁, e₁⟩ := exists_larger N₁ᗮ (d - finrank ℂ N₁ᗮ) (by omega)
  obtain ⟨W, hW₁, hW₂⟩ := exists_common_compl (finrank ℂ V - d) U₁ U₂ (by omega) (by omega)
  have hWd := Submodule.finrank_add_eq_of_isCompl hW₁
  have hWo := W.finrank_add_finrank_orthogonal
  have hdis : Disjoint N₁ᗮ W := hW₁.disjoint.mono_left hU₁
  have hsup := finrank_sup_of_disjoint hdis
  have hcap : (N₁ᗮ ⊔ W)ᗮ = N₁ ⊓ Wᗮ := by
    rw [← Submodule.inf_orthogonal, Submodule.orthogonal_orthogonal]
  have h3 := (N₁ᗮ ⊔ W).finrank_add_finrank_orthogonal
  rw [hcap] at h3
  have h4 := Submodule.finrank_add_inf_finrank_orthogonal
    (inf_le_right : N₁ ⊓ Wᗮ ≤ Wᗮ)
  refine ⟨(N₁ ⊓ Wᗮ)ᗮ ⊓ Wᗮ, W, ?_, ?_, ?_, ?_⟩
  · intro x hx y hy
    exact (Submodule.mem_orthogonal' _ _).1 (Submodule.mem_inf.1 hx).2 y hy
  · intro x hxN hxK
    obtain ⟨ha, hb⟩ := Submodule.mem_inf.1 hxK
    have hc := (Submodule.mem_orthogonal _ _).1 ha x (Submodule.mem_inf.2 ⟨hxN, hb⟩)
    exact inner_self_eq_zero.1 hc
  · intro x hxN hxW
    exact Submodule.disjoint_def.1 hW₂.disjoint x (hU₂ hxN) hxW
  · rcases le_total (finrank ℂ N₂) (finrank ℂ N₁ᗮ) with hle | hle
    · rw [max_eq_right hle] at hd
      have := le_max_left (finrank ℂ V) (finrank ℂ N₁ + finrank ℂ N₂)
      omega
    · rw [max_eq_left hle] at hd
      have := le_max_right (finrank ℂ V) (finrank ℂ N₁ + finrank ℂ N₂)
      omega

/-- **Splitting.** The identity is the sum of two squares of operators that are injective on given
subspaces and have small ranks. -/
theorem exists_split (N₁ N₂ : Submodule ℂ V) :
    ∃ S T : V →ₗ[ℂ] V, (∀ x y, inner ℂ (S x) (S y) + inner ℂ (T x) (T y) = inner ℂ x y) ∧
      (∀ x ∈ N₁, S x = 0 → x = 0) ∧ (∀ x ∈ N₂, T x = 0 → x = 0) ∧
      finrank ℂ (LinearMap.range S) + finrank ℂ (LinearMap.range T) ≤
        max (finrank ℂ V) (finrank ℂ N₁ + finrank ℂ N₂) := by
  obtain ⟨K, W, hKW, hK, hW, hdim⟩ := exists_orthogonal_pair N₁ N₂
  let h₂ : ℂ := ((Real.sqrt 2)⁻¹ : ℝ)
  have hh : h₂ * h₂ = 1 / 2 := by
    simp only [h₂]
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have hhc : (starRingEnd ℂ) h₂ = h₂ := Complex.conj_ofReal _
  have hh0 : h₂ ≠ 0 := by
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
  let S : V →ₗ[ℂ] V := Q + h₂ • (LinearMap.id - P - Q)
  let T : V →ₗ[ℂ] V := P + h₂ • (LinearMap.id - P - Q)
  have hSx : ∀ x, S x = Q x + h₂ • (x - P x - Q x) := fun _ => rfl
  have hTx : ∀ x, T x = P x + h₂ • (x - P x - Q x) := fun _ => rfl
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
    have h1 : Q (Q x + h₂ • (x - P x - Q x)) = 0 := by rw [hS, map_zero]
    rw [map_add, map_smul, map_sub, map_sub, hQQ, hQP, sub_zero, sub_self, smul_zero,
      add_zero] at h1
    rw [h1, zero_add, sub_zero] at hS
    have h2 := sub_eq_zero.1 ((smul_eq_zero.1 hS).resolve_left hh0)
    exact hK x hx (h2 ▸ hPm x)
  · intro x hx hT
    rw [hTx] at hT
    have h1 : P (P x + h₂ • (x - P x - Q x)) = 0 := by rw [hT, map_zero]
    rw [map_add, map_smul, map_sub, map_sub, hPP, hPQ, sub_self, sub_zero, smul_zero,
      add_zero] at h1
    rw [h1, zero_add, sub_zero] at hT
    have h2 := sub_eq_zero.1 ((smul_eq_zero.1 hT).resolve_left hh0)
    exact hW x hx (h2 ▸ hQm x)
  · have h1 := hrank S K fun x hx => by
      rw [hSx, hPK x hx, hQK x hx, sub_self, sub_zero, smul_zero, add_zero]
    have h2 := hrank T W fun x hx => by
      rw [hTx, hPW x hx, hQW x hx, sub_zero, sub_self, smul_zero, add_zero]
    omega

end CrossMoments
