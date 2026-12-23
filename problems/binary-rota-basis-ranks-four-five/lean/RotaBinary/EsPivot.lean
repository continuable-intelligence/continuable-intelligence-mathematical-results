import RotaBinary.EsTransport

/-!
# The sparse-edge case: the pivot law

* `mem_edge_of_flatCoord`: a vector whose coordinates 2, 3 in row 0 ordered by `α` vanish lies on
  the edge `span (A 0 (α 0), A 0 (α 1))`.
* `heavy`: the vectors of `𝔽₂⁴` with at most one zero coordinate, the all-ones vector and the
  four vectors `1 - e a`; `card_heavy_le`: at most five of them (no listing: one insertion and the
  image of `Fin 4`); `mem_heavy`: a vector with no two zero coordinates is heavy.
* **`es_pivot`** (the pivot law): on a frame of three bases with sparse edges some edge of row 0
  holds a vector of another row. Otherwise every foreign vector has at most one zero coordinate in
  the coordinates of row 0 (two zero coordinates `a ≠ b` put it on the edge of row 0 opposite to
  them), so the coordinates of rows 1 and 2 are two four-element subsets of `heavy`, which has at
  most five elements; they share two vectors, and two labelled vectors of row 2 lie on an edge of
  row 1, against sparse edges. No shared-plane hypothesis is used.

## decide sites

Inequalities of fixed indices of Fin 3 and Fin 4 only.
-/

set_option autoImplicit false

namespace RotaBinary

open Matrix

/-- A permutation of `Fin 4` sending `2, 3` to two given distinct indices. -/
theorem exists_perm_two_three (a b : Fin 4) (hab : a ≠ b) :
    ∃ τ : Equiv.Perm (Fin 4), τ 2 = a ∧ τ 3 = b := by
  obtain ⟨τ, h0, h1⟩ := exists_perm_zero_one a b hab
  refine ⟨τ * (Equiv.swap 0 2 * Equiv.swap 1 3), ?_, ?_⟩
  · rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
      Equiv.swap_apply_of_ne_of_ne (by decide : (2 : Fin 4) ≠ 1) (by decide : (2 : Fin 4) ≠ 3),
      Equiv.swap_apply_right, h0]
  · rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, Equiv.swap_apply_right,
      Equiv.swap_apply_of_ne_of_ne (by decide : (1 : Fin 4) ≠ 0) (by decide : (1 : Fin 4) ≠ 2), h1]

/-- Coordinates 2, 3 zero in row 0 ordered by `α`: the vector lies on the edge `(α 0, α 1)`. -/
theorem mem_edge_of_flatCoord (A : Fin 3 → Fin (3 + 1) → Fin (3 + 1) → ZMod 2)
    (hA : ∀ i, LinearIndependent (ZMod 2) (A i)) (α : Equiv.Perm (Fin 4)) (j : Fin 3) (m : Fin 4)
    (h2 : flatCoord A α j m 2 = 0) (h3 : flatCoord A α j m 3 = 0) :
    A j m ∈ Submodule.span (ZMod 2) {A 0 (α 0), A 0 (α 1)} := by
  set M := colMat fun k => A 0 (α k) with hMdef
  have hM : M.det ≠ 0 := det_colMat_ne_zero ((hA 0).comp α α.injective)
  have hMN : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.2 hM)
  have hMa : ∀ k, M *ᵥ Pi.single k 1 = A 0 (α k) := fun k => colMat_mulVec_single _ k
  exact mem_span01_of (a := fun k => A 0 (α k)) hMN hMa h2 h3

/-- The vectors of `𝔽₂⁴` with at most one zero coordinate. -/
def heavy : Finset (Fin 4 → ZMod 2) :=
  insert (fun _ => 1) (Finset.univ.image fun a : Fin 4 => (fun _ => (1 : ZMod 2)) - Pi.single a 1)

/-- At most five heavy vectors. -/
theorem card_heavy_le : heavy.card ≤ 5 := by
  unfold heavy
  refine (Finset.card_insert_le _ _).trans ?_
  have h := Finset.card_image_le (s := (Finset.univ : Finset (Fin 4)))
    (f := fun a : Fin 4 => (fun _ => (1 : ZMod 2)) - Pi.single a 1)
  simp only [Finset.card_univ, Fintype.card_fin] at h
  omega

/-- A vector with no two zero coordinates is heavy. -/
theorem mem_heavy (x : Fin 4 → ZMod 2) (hx : ∀ a b, a ≠ b → x a = 0 → x b = 0 → False) :
    x ∈ heavy := by
  have one_of : ∀ r, x r ≠ 0 → x r = 1 := fun r hr => (zmod_two_cases (x r)).resolve_left hr
  by_cases hz : ∃ a, x a = 0
  · obtain ⟨a, ha⟩ := hz
    refine Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨a, Finset.mem_univ a, ?_⟩)
    funext r
    by_cases hra : r = a
    · rw [hra]
      simp [ha]
    · have h1 : x r = 1 := one_of r (fun h0 => hx a r (Ne.symm hra) ha h0)
      simp [hra, h1]
  · push Not at hz
    refine Finset.mem_insert.2 (Or.inl ?_)
    funext r
    exact one_of r (hz r)

/-- **The pivot law.** On a frame of three bases with sparse edges some edge of row 0
holds a vector of another row. -/
theorem es_pivot (A : Fin 3 → Fin (3 + 1) → Fin (3 + 1) → ZMod 2)
    (hA : ∀ i, LinearIndependent (ZMod 2) (A i)) (hE : EdgeSparse A) :
    ∃ k l : Fin 4, k ≠ l ∧ ∃ j : Fin 3, j ≠ 0 ∧ ∃ m : Fin 4,
      A j m ∈ Submodule.span (ZMod 2) {A 0 k, A 0 l} := by
  by_contra hno
  have hfree : ∀ j : Fin 3, j ≠ 0 → ∀ m : Fin 4, flatCoord A 1 j m ∈ heavy := by
    intro j hj m
    refine mem_heavy _ fun a b hab ha hb => ?_
    obtain ⟨τ, h2, h3⟩ := exists_perm_two_three a b hab
    have e := flatCoord_mul A hA 1 τ j m
    rw [one_mul] at e
    have e2 : flatCoord A τ j m 2 = 0 := by
      rw [e]
      change flatCoord A 1 j m (τ 2) = 0
      rw [h2]
      exact ha
    have e3 : flatCoord A τ j m 3 = 0 := by
      rw [e]
      change flatCoord A 1 j m (τ 3) = 0
      rw [h3]
      exact hb
    exact hno ⟨τ 0, τ 1, τ.injective.ne (by decide), j, hj, m,
      mem_edge_of_flatCoord A hA τ j m e2 e3⟩
  set M := colMat fun k => A 0 ((1 : Equiv.Perm (Fin 4)) k) with hMdef
  have hM : M.det ≠ 0 := det_colMat_ne_zero ((hA 0).comp _ (1 : Equiv.Perm (Fin 4)).injective)
  have hMN : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.2 hM)
  have hinj : ∀ j, Function.Injective (flatCoord A 1 j) := fun j =>
    (li_mulVec hMN (hA j)).injective
  have hback : ∀ j j' m m', flatCoord A 1 j m = flatCoord A 1 j' m' → A j m = A j' m' := by
    intro j j' m m' h
    change M⁻¹ *ᵥ A j m = M⁻¹ *ᵥ A j' m' at h
    have h' := congrArg (fun v => M *ᵥ v) h
    simp only [mulVec_back hMN] at h'
    exact h'
  have c1 : (Finset.univ.image (flatCoord A 1 1)).card = 4 := by
    rw [Finset.card_image_of_injective _ (hinj 1)]
    simp
  have c2 : (Finset.univ.image (flatCoord A 1 2)).card = 4 := by
    rw [Finset.card_image_of_injective _ (hinj 2)]
    simp
  have hsub : Finset.univ.image (flatCoord A 1 1) ∪ Finset.univ.image (flatCoord A 1 2) ⊆
      heavy := by
    refine Finset.union_subset (fun x hx => ?_) (fun x hx => ?_)
    · obtain ⟨m, -, rfl⟩ := Finset.mem_image.1 hx
      exact hfree 1 (by decide) m
    · obtain ⟨m, -, rfl⟩ := Finset.mem_image.1 hx
      exact hfree 2 (by decide) m
  have hu := Finset.card_le_card hsub
  have hi := Finset.card_union_add_card_inter (Finset.univ.image (flatCoord A 1 1))
    (Finset.univ.image (flatCoord A 1 2))
  have h5 := card_heavy_le
  have h1 : 1 < (Finset.univ.image (flatCoord A 1 1) ∩ Finset.univ.image (flatCoord A 1 2)).card :=
    by omega
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.1 h1
  obtain ⟨m, -, hm⟩ := Finset.mem_image.1 (Finset.mem_inter.1 hx).1
  obtain ⟨n, -, hn⟩ := Finset.mem_image.1 (Finset.mem_inter.1 hx).2
  obtain ⟨m', -, hm'⟩ := Finset.mem_image.1 (Finset.mem_inter.1 hy).1
  obtain ⟨n', -, hn'⟩ := Finset.mem_image.1 (Finset.mem_inter.1 hy).2
  have hmm : m ≠ m' := by
    rintro rfl
    exact hxy (hm.symm.trans hm')
  have hnn : n ≠ n' := by
    rintro rfl
    exact hxy (hn.symm.trans hn')
  have e1 : A 2 n = A 1 m := hback 2 1 n m (hn.trans hm.symm)
  have e2 : A 2 n' = A 1 m' := hback 2 1 n' m' (hn'.trans hm'.symm)
  refine hE 1 m m' hmm 2 n 2 n' (by decide) (by decide) (Or.inr hnn) ⟨?_, ?_⟩
  · rw [e1]
    exact Submodule.subset_span (Set.mem_insert _ _)
  · rw [e2]
    exact Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))

end RotaBinary
