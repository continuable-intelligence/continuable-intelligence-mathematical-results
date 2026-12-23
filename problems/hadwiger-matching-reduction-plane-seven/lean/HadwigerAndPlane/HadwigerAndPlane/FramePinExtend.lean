import Mathlib

set_option autoImplicit false

/-!
# Extension of a pin basis by a tuple constraint

The preprint (OpenAI, "A counterexample to Hadwiger's conjecture", 23 September 2026) is read as
literature and credited: the peeling procedure (Section 4): "Given the existing pins, a consistent
tuple constraint can be reduced to a basis of its span modulo the pins." Definitions and proofs are
ours, from mathlib alone; the Lean code of the claim is not used.

* `exists_pin_basis_extension`: a pin basis `A` (with a left inverse) and a tuple of nominal
  directions `C` give `s` columns `σ` of `C` such that `A₂ = [A | C σ]` has a left inverse, every
  column of `C` lies in the span of the columns of `A₂`, and that span has dimension `r + s`; so `s`
  is the rank of `C` modulo the pins.
-/

namespace HadwigerAndPlane

open Matrix

/-- (Section 4): extension of a pin basis by a basis of a tuple of nominal directions modulo the
pins. -/
theorem exists_pin_basis_extension {K : Type*} [Field K] {k u : Type*} [Fintype k]
    [Finite u] {r : ℕ} (A : Matrix k (Fin r) K) (A' : Matrix (Fin r) k K)
    (hA : A' * A = 1) (C : Matrix k u K) :
    ∃ (s : ℕ) (σ : Fin s → u) (A₂ : Matrix k (Fin (r + s)) K) (A₂' : Matrix (Fin (r + s)) k K),
      A₂' * A₂ = 1 ∧ (∀ i, A₂.col (Fin.castAdd s i) = A.col i) ∧
      (∀ j, A₂.col (Fin.natAdd r j) = C.col (σ j)) ∧
      (∀ j, C.col j ∈ Submodule.span K (Set.range A₂.col)) ∧
      Module.finrank K (Submodule.span K (Set.range A₂.col)) = r + s := by
  classical
  have : Fintype u := Fintype.ofFinite u
  -- the pins are independent
  have hAli : LinearIndependent K A.col := by
    rw [← Matrix.mulVec_injective_iff]
    intro x y hxy
    have := congrArg (A' *ᵥ ·) hxy
    simpa [Matrix.mulVec_mulVec, hA] using this
  set v : Fin r ⊕ u → k → K := Sum.elim A.col C.col with hv
  have hs : LinearIndepOn K v (Set.range Sum.inl) := by
    rw [linearIndepOn_range_iff Sum.inl_injective]
    exact hAli
  obtain ⟨b, -, hsb, hspan, hb⟩ := exists_linearIndepOn_extension hs (Set.subset_univ _)
  set S : Finset u := Finset.univ.filter fun j => Sum.inr j ∈ b with hS
  set s := S.card
  let e : Fin s ≃ S := S.equivFin.symm
  let σ : Fin s → u := fun j => (e j).1
  have hσ : Function.Injective σ := fun j j' hj => e.injective (Subtype.ext hj)
  let φ : Fin (r + s) → Fin r ⊕ u := fun i => Sum.map id σ (finSumFinEquiv.symm i)
  have hφ : Function.Injective φ := fun i i' h =>
    finSumFinEquiv.symm.injective ((Sum.map_injective.2 ⟨Function.injective_id, hσ⟩) h)
  have hrange : Set.range φ = b := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      rcases h : finSumFinEquiv.symm i with i₁ | j
      · simp only [φ, h, Sum.map_inl, id]
        exact hsb ⟨i₁, rfl⟩
      · simp only [φ, h, Sum.map_inr]
        have h' := (e j).2
        exact (Finset.mem_filter.1 h').2
    · intro hx
      rcases x with i₁ | j
      · exact ⟨finSumFinEquiv (Sum.inl i₁), by simp [φ]⟩
      · have hj : j ∈ S := by simpa [hS] using hx
        refine ⟨finSumFinEquiv (Sum.inr (e.symm ⟨j, hj⟩)), ?_⟩
        simp [φ, σ]
  let A₂ : Matrix k (Fin (r + s)) K := Matrix.of fun a i => v (φ i) a
  have hcol : A₂.col = v ∘ φ := rfl
  have hli : LinearIndependent K A₂.col := by
    rw [hcol, ← linearIndepOn_range_iff hφ, hrange]
    exact hb
  have hspan2 : ∀ j, C.col j ∈ Submodule.span K (Set.range A₂.col) := by
    intro j
    have h1 : v (Sum.inr j) ∈ Submodule.span K (v '' b) :=
      hspan ⟨Sum.inr j, Set.mem_univ _, rfl⟩
    rw [hcol, Set.range_comp, hrange]
    exact h1
  -- a left inverse of the extended basis
  have hinj : Function.Injective A₂.mulVec := Matrix.mulVec_injective_iff.2 hli
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective A₂.mulVecLin
    (LinearMap.ker_eq_bot.2 hinj)
  refine ⟨s, σ, A₂, LinearMap.toMatrix' g, ?_, ?_, ?_, hspan2, ?_⟩
  · apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul, Matrix.toLin'_toMatrix', Matrix.toLin'_one, Matrix.toLin'_apply', hg]
  · intro i
    rw [hcol]
    simp [φ, v]
  · intro j
    rw [hcol]
    simp [φ, v]
  · rw [finrank_span_eq_card hli, Fintype.card_fin]

end HadwigerAndPlane
