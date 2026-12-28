import RotaBinary.Statement

/-!
# The binary vector matroid of a labelling

For a labelling `φ : α → Fin m → ZMod 2`, the sets on which `φ` is linearly independent are the
independent sets of a matroid on `α` (ground set `univ`). The augmentation property is the exchange
property of linear independence: if no element of `J \ I` keeps `I` independent, every label of `J`
lies in the span of the labels of `I`, and comparing the ranks of the two spans gives
`J.encard ≤ I.encard`.
-/

set_option autoImplicit false

namespace RotaBinary

open Set Submodule

universe u

variable {α : Type u} {m : ℕ}

/-- Augmentation for linear independence of a labelling. -/
theorem linearIndepOn_augment (φ : α → Fin m → ZMod 2) {I J : Set α}
    (hI : LinearIndepOn (ZMod 2) φ I) (hJ : LinearIndepOn (ZMod 2) φ J)
    (hlt : I.encard < J.encard) :
    ∃ e ∈ J, e ∉ I ∧ LinearIndepOn (ZMod 2) φ (insert e I) := by
  by_contra! h
  have hsub : φ '' J ⊆ span (ZMod 2) (φ '' I) := by
    rintro _ ⟨e, heJ, rfl⟩
    by_cases heI : e ∈ I
    · exact subset_span ⟨e, heI, rfl⟩
    · by_contra hn
      exact h e heJ heI ((linearIndepOn_insert heI).2 ⟨hI, hn⟩)
  have hle : span (ZMod 2) (φ '' J) ≤ span (ZMod 2) (φ '' I) := span_le.2 hsub
  have := OrderHomClass.mono Cardinal.toENat (Submodule.rank_mono hle)
  rw [toENat_rank_span_set hJ, toENat_rank_span_set hI] at this
  exact (lt_irrefl _ (hlt.trans_le this))

/-- An independent set of a labelling has at most `m` elements. -/
theorem linearIndepOn_encard_le (φ : α → Fin m → ZMod 2) {I : Set α}
    (hI : LinearIndepOn (ZMod 2) φ I) : I.encard ≤ m := by
  have := hI.encard_le_toENat_rank
  rwa [rank_fin_fun, Cardinal.toENat_nat] at this

/-- The vector matroid of the labelling `φ` over the field with two elements. -/
noncomputable def vecMatroid (φ : α → Fin m → ZMod 2) : Matroid α :=
  (IndepMatroid.ofBddAugment univ (LinearIndepOn (ZMod 2) φ) (linearIndepOn_empty (ZMod 2) φ)
    (fun _ _ hJ hIJ => hJ.mono hIJ) (fun _ _ hI hJ hlt => linearIndepOn_augment φ hI hJ hlt)
    ⟨m, fun _ hI => linearIndepOn_encard_le φ hI⟩ (fun _ _ => subset_univ _)).matroid

@[simp] theorem vecMatroid_E (φ : α → Fin m → ZMod 2) : (vecMatroid φ).E = univ := rfl

@[simp] theorem vecMatroid_indep_iff (φ : α → Fin m → ZMod 2) {I : Set α} :
    (vecMatroid φ).Indep I ↔ LinearIndepOn (ZMod 2) φ I := by
  simp [vecMatroid]

/-- The vector matroid of a labelling is binary. -/
theorem isBinary_vecMatroid (φ : α → Fin m → ZMod 2) : IsBinary (vecMatroid φ) :=
  ⟨m, φ, fun I => by simp⟩

/-- In the vector matroid of a labelling by `Fin n → ZMod 2`, the range of a map `f : Fin n → α`
whose labels are linearly independent is a basis. -/
theorem isBase_range_of_linearIndependent {n : ℕ} (φ : α → Fin n → ZMod 2) {f : Fin n → α}
    (hf : LinearIndependent (ZMod 2) (φ ∘ f)) : (vecMatroid φ).IsBase (range f) := by
  have hinj : Function.Injective f := fun a b h => hf.injective (by simp [h])
  have hind : (vecMatroid φ).Indep (range f) := by
    rw [vecMatroid_indep_iff, linearIndepOn_range_iff hinj]
    exact hf
  have htop : span (ZMod 2) (φ '' range f) = ⊤ := by
    rw [← range_comp]
    exact hf.span_eq_top_of_card_eq_finrank' (by simp)
  refine hind.isBase_of_forall_insert fun e he hins => ?_
  rw [vecMatroid_indep_iff, linearIndepOn_insert he.2] at hins
  exact hins.2 (htop ▸ mem_top)

/-- A vector matroid of a labelling by `Fin n → ZMod 2` with `n` labels linearly independent has
rank `n`. -/
theorem eRank_vecMatroid {n : ℕ} (φ : α → Fin n → ZMod 2) {f : Fin n → α}
    (hf : LinearIndependent (ZMod 2) (φ ∘ f)) : (vecMatroid φ).eRank = n := by
  have hinj : Function.Injective f := fun a b h => hf.injective (by simp [h])
  rw [← (isBase_range_of_linearIndependent φ hf).encard_eq_eRank, ← image_univ,
    hinj.injOn.encard_image, encard_univ, ENat.card_eq_coe_fintype_card, Fintype.card_fin]

end RotaBinary
