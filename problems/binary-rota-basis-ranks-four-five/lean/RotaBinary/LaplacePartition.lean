import RotaBinary.Statement

/-!
# Complementary diagonal blocks of an invertible matrix over `𝔽₂`

`exists_laplace_partition`: if `M`, with rows and columns indexed by `α ⊕ β`, is invertible over
`𝔽₂`, then some reordering `τ` of its columns makes both diagonal blocks invertible: the
`α × α` block `M (inl a) (τ (inl a'))` and the `β × β` block `M (inr b) (τ (inr b'))`.

Over `𝔽₂` the determinant is the sum of the products along all permutations
(`det_eq_sum_prod_zmod_two`). The permutations `σ` with `σ (inl α) = τ (inl α)` form the coset
`τ (Perm α × Perm β)` (`Equiv.Perm.mem_sumCongrHom_range_of_perm_mapsTo_inl`), and the sum over
that coset is the product of the two block determinants (`sum_coset_eq_det_mul_det`). So the
determinant is the sum, over the cosets, of the products of the complementary block determinants
(the Laplace expansion along the rows `inl α`, with no signs in characteristic two), and a nonzero
determinant has a coset with a nonzero term.
-/

set_option autoImplicit false

namespace RotaBinary

open Matrix Finset

/-- Over `𝔽₂` the determinant is the sum, over all permutations, of the products of the entries
`M i (σ i)`. -/
theorem det_eq_sum_prod_zmod_two {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι (ZMod 2)) : M.det = ∑ σ : Equiv.Perm ι, ∏ i, M i (σ i) := by
  rw [← Matrix.det_transpose, Matrix.det_apply]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
  · simp [h]
  · simp [h, Units.smul_def, ZMod.neg_eq_self_mod_two]

variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

/-- The image of the rows `inl α` under a column permutation. -/
def leftImage (σ : Equiv.Perm (α ⊕ β)) : Finset (α ⊕ β) :=
  Finset.univ.image fun a => σ (Sum.inl a)

omit [Fintype β] in
theorem leftImage_mul_sumCongr (τ : Equiv.Perm (α ⊕ β)) (p : Equiv.Perm α) (q : Equiv.Perm β) :
    leftImage (τ * Equiv.Perm.sumCongr p q) = leftImage τ := by
  ext x
  simp only [leftImage, Finset.mem_image, Finset.mem_univ, true_and, Equiv.Perm.mul_apply,
    Equiv.Perm.sumCongr_apply, Sum.map_inl]
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨p a, rfl⟩
  · rintro ⟨a, rfl⟩
    exact ⟨p.symm a, by simp⟩

/-- The sum over the coset `τ (Perm α × Perm β)` is the product of the two diagonal block
determinants of the columns reordered by `τ`. -/
theorem sum_coset_eq_det_mul_det (M : Matrix (α ⊕ β) (α ⊕ β) (ZMod 2))
    (τ : Equiv.Perm (α ⊕ β)) :
    ∑ σ ∈ Finset.univ.filter (fun σ => leftImage σ = leftImage τ), ∏ x, M x (σ x) =
      (Matrix.of fun a a' => M (Sum.inl a) (τ (Sum.inl a'))).det *
        (Matrix.of fun b b' => M (Sum.inr b) (τ (Sum.inr b'))).det := by
  rw [det_eq_sum_prod_zmod_two, det_eq_sum_prod_zmod_two, Finset.sum_mul_sum,
    ← Finset.sum_product']
  symm
  refine Finset.sum_bij (fun pq _ => τ * Equiv.Perm.sumCongr pq.1 pq.2) ?_ ?_ ?_ ?_
  · intro pq _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact leftImage_mul_sumCongr τ pq.1 pq.2
  · intro pq _ pq' _ h
    have h1 : Equiv.Perm.sumCongr pq.1 pq.2 = Equiv.Perm.sumCongr pq'.1 pq'.2 :=
      mul_left_cancel h
    have h2 : Equiv.Perm.sumCongrHom α β pq = Equiv.Perm.sumCongrHom α β pq' := by
      simpa using h1
    exact Equiv.Perm.sumCongrHom_injective h2
  · intro σ hσ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
    have hmaps : Set.MapsTo (τ⁻¹ * σ) (Set.range Sum.inl) (Set.range Sum.inl) := by
      rintro _ ⟨a, rfl⟩
      have hmem : σ (Sum.inl a) ∈ leftImage τ := by
        rw [← hσ]
        exact Finset.mem_image_of_mem _ (Finset.mem_univ a)
      obtain ⟨a', -, ha'⟩ := Finset.mem_image.1 hmem
      refine ⟨a', ?_⟩
      simp [Equiv.Perm.mul_apply, ← ha']
    obtain ⟨pq, hpq⟩ := Equiv.Perm.mem_sumCongrHom_range_of_perm_mapsTo_inl hmaps
    refine ⟨pq, Finset.mem_univ _, ?_⟩
    have h3 : Equiv.Perm.sumCongr pq.1 pq.2 = τ⁻¹ * σ := by simpa using hpq
    rw [h3, mul_inv_cancel_left]
  · intro pq _
    rw [Fintype.prod_sum_type]
    simp [Equiv.Perm.mul_apply]

/-- **Laplace partition over `𝔽₂`.** An invertible matrix has a reordering of its columns whose
two diagonal blocks are invertible. -/
theorem exists_laplace_partition (M : Matrix (α ⊕ β) (α ⊕ β) (ZMod 2)) (hM : M.det ≠ 0) :
    ∃ τ : Equiv.Perm (α ⊕ β),
      (Matrix.of fun a a' => M (Sum.inl a) (τ (Sum.inl a'))).det ≠ 0 ∧
        (Matrix.of fun b b' => M (Sum.inr b) (τ (Sum.inr b'))).det ≠ 0 := by
  rw [det_eq_sum_prod_zmod_two] at hM
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ.image leftImage)
    (g := leftImage) (fun σ _ => Finset.mem_image_of_mem _ (Finset.mem_univ σ))] at hM
  obtain ⟨P, hP, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hM
  obtain ⟨τ, -, rfl⟩ := Finset.mem_image.1 hP
  refine ⟨τ, ?_⟩
  rw [sum_coset_eq_det_mul_det] at hne
  exact ⟨left_ne_zero_of_mul hne, right_ne_zero_of_mul hne⟩

end RotaBinary
