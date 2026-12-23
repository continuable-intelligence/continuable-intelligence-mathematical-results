import RotaBinary.Bridge

/-!
# The bridge, backward direction: the vector form gives the matroid form

Let `M` be binary of rank `n + 1`, represented by `φ : α → Fin m → ZMod 2`, with bases
`B 0, …, B n`. Every label of an element of a basis lies in the span `W` of the labels of `B 0`
(a basis is a maximal independent set), and the labels of `B 0` form a basis of `W`. Coordinates
in that basis carry the labels of every `B i` to a basis of `𝔽₂ⁿ⁺¹`; a solution of the vector form
gives row permutations whose columns have independent labels, hence are independent sets of size
`n + 1` = the rank, hence bases.
-/

set_option autoImplicit false

namespace RotaBinary

open Set Submodule

universe u

/-- An independent set whose size is the (finite) rank is a basis. -/
theorem isBase_of_indep_of_encard {α : Type u} {M : Matroid α} {I : Set α} {n : ℕ}
    (hI : M.Indep I) (hr : M.eRank = n) (hc : I.encard = n) : M.IsBase I := by
  obtain ⟨B', hB', hIB'⟩ := hI.exists_isBase_superset
  have hB'c : B'.encard = n := by rw [hB'.encard_eq_eRank, hr]
  have : I = B' := (finite_of_encard_eq_coe hc).eq_of_subset_of_encard_le hIB' (by rw [hB'c, hc])
  exact this ▸ hB'

/-- The vector form of Rota's basis conjecture over `𝔽₂ⁿ` in every dimension implies the matroid
form for all binary matroids. -/
theorem statement_of_vectorStatement (h : VectorStatement) : Statement.{u} := by
  intro α M hbin n hr B hB hdisj
  obtain _ | n := n
  · exact ⟨fun i => i.elim0, fun i => i.elim0, fun j => j.elim0⟩
  obtain ⟨m, φ, hφ⟩ := hbin
  -- every basis has `n + 1` elements; enumerate it
  have hcard : ∀ i, Nat.card (B i) = n + 1 := by
    intro i
    have hc : (B i).encard = (n + 1 : ℕ) := by rw [(hB i).encard_eq_eRank, hr]
    rw [Nat.card_coe_set_eq, ← Nat.cast_inj (R := ℕ∞), (finite_of_encard_eq_coe hc).cast_ncard_eq,
      hc]
  have : ∀ i, Finite (B i) := fun i =>
    (finite_of_encard_eq_coe (by rw [(hB i).encard_eq_eRank, hr])).to_subtype
  let e : ∀ i, Fin (n + 1) ≃ B i := fun i => (Finite.equivFinOfCardEq (hcard i)).symm
  -- labels of the bases are linearly independent
  have hli : ∀ i, LinearIndependent (ZMod 2) (fun k => φ (e i k)) := by
    intro i
    have := ((hφ (B i)).1 (hB i).indep).2
    exact this.comp (e i) (e i).injective
  -- the span of the labels of `B 0` contains the labels of every basis
  let W := span (ZMod 2) (range fun k => φ (e 0 k))
  have hrange0 : (range fun k => φ (e 0 k)) = φ '' B 0 := by
    ext x
    constructor
    · rintro ⟨k, rfl⟩
      exact ⟨e 0 k, (e 0 k).2, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨(e 0).symm ⟨y, hy⟩, by simp⟩
  have hmem : ∀ x ∈ M.E, φ x ∈ W := by
    intro x hx
    by_cases hx0 : x ∈ B 0
    · exact subset_span ⟨(e 0).symm ⟨x, hx0⟩, by simp⟩
    · have hdep := (hB 0).insert_dep ⟨hx, hx0⟩
      have hnot : ¬ LinearIndepOn (ZMod 2) φ (insert x (B 0)) := fun hin =>
        hdep.not_indep ((hφ _).2 ⟨insert_subset hx (hB 0).subset_ground, hin⟩)
      rw [linearIndepOn_insert hx0] at hnot
      by_contra hn
      refine hnot ⟨((hφ (B 0)).1 (hB 0).indep).2, ?_⟩
      rwa [← hrange0]
  let bW : Module.Basis (Fin (n + 1)) (ZMod 2) W := Module.Basis.span (hli 0)
  have hmemB : ∀ i k, φ (e i k) ∈ W := fun i k => hmem _ ((hB i).subset_ground (e i k).2)
  let V : Fin (n + 1) → Fin (n + 1) → Fin (n + 1) → ZMod 2 :=
    fun i k => bW.equivFun ⟨φ (e i k), hmemB i k⟩
  have hker : LinearMap.ker (bW.equivFun : W →ₗ[ZMod 2] Fin (n + 1) → ZMod 2) = ⊥ :=
    LinearEquiv.ker _
  -- independence transported to coordinates and back
  have hto : ∀ (f : Fin (n + 1) → α) (hf : ∀ k, φ (f k) ∈ W),
      LinearIndependent (ZMod 2) (fun k => bW.equivFun ⟨φ (f k), hf k⟩) ↔
        LinearIndependent (ZMod 2) (fun k => φ (f k)) := by
    intro f hf
    rw [show (fun k => bW.equivFun ⟨φ (f k), hf k⟩) =
        (bW.equivFun : W →ₗ[ZMod 2] Fin (n + 1) → ZMod 2) ∘ fun k => ⟨φ (f k), hf k⟩ from rfl,
      LinearMap.linearIndependent_iff _ hker]
    rw [← LinearMap.linearIndependent_iff W.subtype (Submodule.ker_subtype W)]
    rfl
  have hV : ∀ i, LinearIndependent (ZMod 2) (V i) := fun i =>
    (hto (fun k => e i k) (hmemB i)).2 (hli i)
  obtain ⟨σ, hσ⟩ := h (n + 1) V hV
  refine ⟨fun i j => e i (σ i j), fun i => ⟨fun j _ => (e i (σ i j)).2, ?_, ?_⟩, fun j => ?_⟩
  · intro a _ b _ hab
    exact (σ i).injective ((e i).injective (Subtype.ext hab))
  · intro x hx
    exact ⟨(σ i).symm ((e i).symm ⟨x, hx⟩), mem_univ _, by simp⟩
  · have hcol : LinearIndependent (ZMod 2) (fun i => φ (e i (σ i j))) :=
      (hto (fun i => e i (σ i j)) (fun i => hmemB i _)).1 (hσ j)
    have hinj : Function.Injective (fun i => (e i (σ i j) : α)) :=
      fun a b hab => hcol.injective (by simp only [hab])
    refine isBase_of_indep_of_encard ((hφ _).2 ⟨?_, ?_⟩) hr ?_
    · rintro _ ⟨i, rfl⟩
      exact (hB i).subset_ground (e i (σ i j)).2
    · rw [linearIndepOn_range_iff hinj]
      exact hcol
    · rw [← image_univ, hinj.injOn.encard_image, encard_univ, ENat.card_eq_coe_fintype_card,
        Fintype.card_fin]

end RotaBinary
