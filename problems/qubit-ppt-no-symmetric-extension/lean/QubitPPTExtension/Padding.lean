import QubitPPTExtension.SixFails

/-!
# PPT states without a symmetric extension for every `n ≥ 6`

`exists_ppt_not_bSymExtendible_six` (module `SixFails`) gives a state `rhoSix` on `ℂ² ⊗ ℂ⁶` with
`ρ ≥ 0`, `ρ^{T_A} ≥ 0` and no `B`-symmetric extension. This file transports it to `ℂ² ⊗ ℂⁿ` for
every `n ≥ 6` (`exists_ppt_not_bSymExtendible_of_six_le`).

For an embedding `e : m ↪ n` let `E = 1 ⊗ e : ℂ² ⊗ ℂ^m → ℂ² ⊗ ℂⁿ` (`embB`) and
`pad ρ = E ρ Eᴴ` (`padB`).

* `pad` preserves `ρ ≥ 0` (congruence) and commutes with the partial transpose on the qubit
  (`ptA_padB`), so it preserves PPT.
* `pad` reflects `B`-symmetric extendibility (`bSymExtendible_of_padB`). Let `σ ≥ 0` be a
  swap-invariant extension of `pad ρ`. For `l` outside the image of `e`, the swap gives
  `σ_{(a,k,l),(a,k,l)} = σ_{(a,l,k),(a,l,k)}`, and these terms, summed over `k`, form the diagonal
  entry `(pad ρ)_{(a,l),(a,l)} = 0`; so each vanishes. A positive semidefinite matrix with a zero
  diagonal entry has the whole column zero (`apply_eq_zero_of_diag_eq_zero`). Hence in
  `tr_3 σ = pad ρ` only the terms with `l` in the image of `e` survive, and the compression of
  `σ` to `(ℂ² ⊗ ℂ^m) ⊗ ℂ^m` along `e` (`compB`) is a swap-invariant extension of `ρ`; it is
  positive semidefinite as a principal submatrix.
-/

set_option autoImplicit false

noncomputable section

open Matrix
open scoped ComplexOrder

namespace QubitPPTExtension

/-- A positive semidefinite matrix with a zero diagonal entry `M x x = 0` has the column `x`
equal to zero. -/
theorem apply_eq_zero_of_diag_eq_zero {ι : Type*} [Finite ι]
    (M : Matrix ι ι ℂ) (hM : M.PosSemidef) (x y : ι) (h : M x x = 0) : M y x = 0 := by
  cases nonempty_fintype ι
  classical
  have h0 : star (tv x x 1 0) ⬝ᵥ (M *ᵥ tv x x 1 0) = 0 := by
    rw [quad_two M x x 1 0, h]
    simp
  have hv := (hM.dotProduct_mulVec_zero_iff _).1 h0
  have := congrFun hv y
  simpa [tv, mulVec, dotProduct, Pi.single_apply] using this

section Pad

variable {m n : Type*}

/-- The isometry `1 ⊗ e : ℂ² ⊗ ℂ^m → ℂ² ⊗ ℂⁿ` of an embedding `e : m ↪ n`. -/
def embB [DecidableEq n] (e : m ↪ n) : Matrix (Fin 2 × n) (Fin 2 × m) ℂ :=
  of fun x s => if x = (s.1, e s.2) then 1 else 0

/-- Padding of a state on `ℂ² ⊗ ℂ^m` by zeros to `ℂ² ⊗ ℂⁿ`: `(1 ⊗ e) ρ (1 ⊗ e)ᴴ`. -/
def padB [Fintype m] [DecidableEq n] (e : m ↪ n) (M : Matrix (Fin 2 × m) (Fin 2 × m) ℂ) :
    Matrix (Fin 2 × n) (Fin 2 × n) ℂ :=
  embB e * M * (embB e)ᴴ

/-- Compression of `σ` on `(ℂ² ⊗ ℂⁿ) ⊗ ℂⁿ` to `(ℂ² ⊗ ℂ^m) ⊗ ℂ^m` along `e` in both copies. -/
def compB (e : m ↪ n) (σ : Matrix ((Fin 2 × n) × n) ((Fin 2 × n) × n) ℂ) :
    Matrix ((Fin 2 × m) × m) ((Fin 2 × m) × m) ℂ :=
  σ.submatrix (fun x => ((x.1.1, e x.1.2), e x.2)) (fun x => ((x.1.1, e x.1.2), e x.2))

theorem embB_mul_apply_emb [Fintype m] [DecidableEq n]
    (e : m ↪ n) {k : Type*} (N : Matrix (Fin 2 × m) k ℂ) (a : Fin 2)
    (i : m) (t : k) : (embB e * N) (a, e i) t = N (a, i) t := by
  rw [mul_apply, Finset.sum_eq_single (a, i)]
  · simp [embB]
  · rintro ⟨b, j⟩ _ hne
    have hx : ¬ ((a, e i) = (b, e j)) := by
      intro h
      simp only [Prod.mk.injEq, e.injective.eq_iff] at h
      exact hne (by rw [h.1, h.2])
    simp only [embB, of_apply, if_neg hx, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem embB_mul_apply_out [Fintype m] [DecidableEq n]
    (e : m ↪ n) {k : Type*} (N : Matrix (Fin 2 × m) k ℂ)
    (x : Fin 2 × n) (hx : ∀ i, e i ≠ x.2) (t : k) : (embB e * N) x t = 0 := by
  rw [mul_apply]
  refine Finset.sum_eq_zero fun s _ => ?_
  have hs : ¬ (x = (s.1, e s.2)) := fun h => hx s.2 (by rw [h])
  simp only [embB, of_apply, if_neg hs, zero_mul]

theorem mul_embB_conj_apply_emb [Fintype m] [DecidableEq n]
    (e : m ↪ n) {k : Type*} (N : Matrix k (Fin 2 × m) ℂ) (s : k)
    (b : Fin 2) (j : m) : (N * (embB e)ᴴ) s (b, e j) = N s (b, j) := by
  rw [mul_apply, Finset.sum_eq_single (b, j)]
  · simp [embB]
  · rintro ⟨c, l⟩ _ hne
    have hx : ¬ ((b, e j) = (c, e l)) := by
      intro h
      simp only [Prod.mk.injEq, e.injective.eq_iff] at h
      exact hne (by rw [h.1, h.2])
    simp only [conjTranspose_apply, embB, of_apply, if_neg hx, star_zero, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem mul_embB_conj_apply_out [Fintype m] [DecidableEq n]
    (e : m ↪ n) {k : Type*} (N : Matrix k (Fin 2 × m) ℂ) (s : k)
    (y : Fin 2 × n) (hy : ∀ j, e j ≠ y.2) : (N * (embB e)ᴴ) s y = 0 := by
  rw [mul_apply]
  refine Finset.sum_eq_zero fun u _ => ?_
  have hu : ¬ (y = (u.1, e u.2)) := fun h => hy u.2 (by rw [h])
  simp only [conjTranspose_apply, embB, of_apply, if_neg hu, star_zero, mul_zero]

theorem padB_apply_emb [Fintype m] [DecidableEq n]
    (e : m ↪ n) (M : Matrix (Fin 2 × m) (Fin 2 × m) ℂ) (a b : Fin 2)
    (i j : m) : padB e M (a, e i) (b, e j) = M (a, i) (b, j) := by
  rw [padB, mul_embB_conj_apply_emb, embB_mul_apply_emb]

theorem padB_apply_left_out [Fintype m] [DecidableEq n]
    (e : m ↪ n) (M : Matrix (Fin 2 × m) (Fin 2 × m) ℂ)
    (x y : Fin 2 × n) (hx : ∀ i, e i ≠ x.2) : padB e M x y = 0 := by
  rw [padB, mul_apply]
  exact Finset.sum_eq_zero fun u _ => by rw [embB_mul_apply_out e M x hx, zero_mul]

theorem padB_apply_right_out [Fintype m] [DecidableEq n]
    (e : m ↪ n) (M : Matrix (Fin 2 × m) (Fin 2 × m) ℂ)
    (x y : Fin 2 × n) (hy : ∀ j, e j ≠ y.2) : padB e M x y = 0 := by
  rw [padB, mul_embB_conj_apply_out e _ x y hy]

theorem padB_posSemidef [Fintype m] [Finite n] [DecidableEq n]
    (e : m ↪ n) {M : Matrix (Fin 2 × m) (Fin 2 × m) ℂ}
    (hM : M.PosSemidef) : (padB e M).PosSemidef := by
  cases nonempty_fintype n
  exact hM.mul_mul_conjTranspose_same _

/-- Padding commutes with the partial transpose on the qubit. -/
theorem ptA_padB [Fintype m] [DecidableEq n]
    (e : m ↪ n) (M : Matrix (Fin 2 × m) (Fin 2 × m) ℂ) :
    ptA (padB e M) = padB e (ptA M) := by
  ext ⟨a, i⟩ ⟨b, j⟩
  change padB e M (b, i) (a, j) = padB e (ptA M) (a, i) (b, j)
  by_cases hi : ∃ i', e i' = i
  · by_cases hj : ∃ j', e j' = j
    · obtain ⟨i', rfl⟩ := hi
      obtain ⟨j', rfl⟩ := hj
      rw [padB_apply_emb, padB_apply_emb]
      rfl
    · push Not at hj
      rw [padB_apply_right_out e _ _ _ hj, padB_apply_right_out e _ _ _ hj]
  · push Not at hi
    rw [padB_apply_left_out e _ _ _ hi, padB_apply_left_out e _ _ _ hi]

/-- **Padding reflects `B`-symmetric extendibility.** If the zero-padded state `(1 ⊗ e) ρ (1 ⊗ e)ᴴ`
has a `B`-symmetric extension, so has `ρ`: the compression of the extension along `e`. -/
theorem bSymExtendible_of_padB [Fintype m] [Fintype n] [DecidableEq n]
    (e : m ↪ n) (ρ : Matrix (Fin 2 × m) (Fin 2 × m) ℂ)
    (h : BSymExtendible (padB e ρ)) : BSymExtendible ρ := by
  obtain ⟨σ, hσ, hsw, htr⟩ := h
  -- the diagonal of `σ` vanishes where the last index lies outside the image of `e`
  have hdiag : ∀ (a : Fin 2) (k l : n), (∀ i, e i ≠ l) → σ ((a, k), l) ((a, k), l) = 0 := by
    intro a k l hl
    have hsum : ∑ k', σ ((a, l), k') ((a, l), k') = 0 := by
      have h1 := congrFun (congrFun htr (a, l)) (a, l)
      rw [padB_apply_left_out e ρ (a, l) (a, l) hl] at h1
      simpa [trThird] using h1
    have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun k' _ => hσ.diag_nonneg)).1 hsum k
      (Finset.mem_univ _)
    have hs := congrFun (congrFun hsw ((a, l), k)) ((a, l), k)
    simp only [swapBB, of_apply] at hs
    rw [hs]
    exact hz
  refine ⟨compB e σ, hσ.submatrix _, ?_, ?_⟩
  · ext x y
    exact congrFun (congrFun hsw ((x.1.1, e x.1.2), e x.2)) ((y.1.1, e y.1.2), e y.2)
  · ext ⟨a, i⟩ ⟨b, j⟩
    have h1 := congrFun (congrFun htr (a, e i)) (b, e j)
    rw [padB_apply_emb] at h1
    rw [← h1]
    have hsub := Finset.sum_subset (Finset.subset_univ (Finset.univ.map e))
      (f := fun l => σ ((a, e i), l) ((b, e j), l)) (fun l _ hl => by
        have hl' : ∀ k, e k ≠ l := fun k hk =>
          hl (Finset.mem_map.2 ⟨k, Finset.mem_univ _, hk⟩)
        exact apply_eq_zero_of_diag_eq_zero σ hσ _ _ (hdiag b (e j) l hl'))
    simp only [Finset.sum_map] at hsub
    simpa [trThird, compB] using hsub

theorem not_bSymExtendible_padB [Fintype m] [Fintype n] [DecidableEq n]
    (e : m ↪ n) {ρ : Matrix (Fin 2 × m) (Fin 2 × m) ℂ}
    (h : ¬ BSymExtendible ρ) : ¬ BSymExtendible (padB e ρ) :=
  fun h' => h (bSymExtendible_of_padB e ρ h')

end Pad

/-- **No symmetric extension for every `n ≥ 6`.** For each `n ≥ 6` there is a state `ρ` on `ℂ² ⊗ ℂⁿ`
with `ρ ≥ 0` and `ρ^{T_A} ≥ 0` that has no `B`-symmetric extension: no `σ ≥ 0` on
`ℂ² ⊗ ℂⁿ ⊗ ℂⁿ` with `(1 ⊗ F) σ (1 ⊗ F) = σ` and `tr_3 σ = ρ`. The witness is `rhoSix` padded by
zeros along `Fin 6 ↪ Fin n`. -/
theorem exists_ppt_not_bSymExtendible_of_six_le : ∀ n, 6 ≤ n →
    ∃ ρ : Matrix (Fin 2 × Fin n) (Fin 2 × Fin n) ℂ, ρ.PosSemidef ∧ (ptA ρ).PosSemidef ∧
      ¬ ∃ σ : Matrix ((Fin 2 × Fin n) × Fin n) ((Fin 2 × Fin n) × Fin n) ℂ,
        σ.PosSemidef ∧ swapBB σ = σ ∧ trThird σ = ρ := by
  intro n hn
  refine ⟨padB (Fin.castLEEmb hn) rhoSix, padB_posSemidef _ rhoSix_posSemidef, ?_,
    not_bSymExtendible_padB _ rhoSix_not_bSymExtendible⟩
  rw [ptA_padB]
  exact padB_posSemidef _ ptA_rhoSix_posSemidef

end QubitPPTExtension

end
