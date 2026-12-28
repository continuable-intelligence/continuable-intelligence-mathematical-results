import RotaBinary.SharedHyperplaneArrangement

/-!
# Hollow arrangements of bases adapted to one complete flag

Let `b` be a basis of `𝔽₂ⁿ` and let every row `L i`, in some order `ρ i`, be `b` times an
upper unitriangular matrix: `L i (ρ i k) - b k` lies in the span of the `b k'` with `k < k'`.
Then the rows admit a hollow arrangement, by the array `hollowArray`. In the coordinates of
`b` the entry of symbol `k` has leading index `k`; a column holds distinct leading indices,
so it is independent, and the column missing the index `k` forces the coordinate `k` of a
common vector of all spans to vanish once the lower coordinates vanish.

* `coeff_eq_zero_of_lead`, `coord_eq_zero_of_lead`, `linearIndependent_of_lead`: families with
  distinct leading indices.
* **`hollowArrangement_of_flag`**: rows adapted to one complete flag, every `n`.
* **`exists_columnNormal_of_flag`**: `R2'` on the frames of `n` bases of `𝔽₂ⁿ⁺¹` adapted to one
  complete flag.

## decide sites

None.
-/

set_option autoImplicit false

namespace RotaBinary

open Matrix Finset

section Lead

variable {n : ℕ} {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]

/-- **Leading indices.** If the members `y s` have distinct leading indices `ℓ s` for the
coordinates `coord`, and the coordinates of `∑ a s • y s` below `K` vanish, then `a s = 0`
whenever `ℓ s < K`. -/
theorem coeff_eq_zero_of_lead {ι : Type*} [Fintype ι] (coord : Fin n → V →ₗ[ZMod 2] ZMod 2)
    (y : ι → V) (ℓ : ι → Fin n) (hℓ : Function.Injective ℓ)
    (hlow : ∀ s k, k < ℓ s → coord k (y s) = 0) (hlead : ∀ s, coord (ℓ s) (y s) = 1)
    (a : ι → ZMod 2) (K : ℕ) (hw : ∀ k : Fin n, k.val < K → coord k (∑ s, a s • y s) = 0) :
    ∀ s, (ℓ s).val < K → a s = 0 := by
  classical
  have key : ∀ j, ∀ s, (ℓ s).val = j → j < K → a s = 0 := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      intro s hs hK
      have h0 := hw (ℓ s) (by omega)
      rw [map_sum, Finset.sum_eq_single s] at h0
      · rwa [map_smul, hlead, smul_eq_mul, mul_one] at h0
      · intro t _ hts
        rcases lt_trichotomy (ℓ t) (ℓ s) with hlt | heq | hgt
        · have hlt' := Fin.lt_def.1 hlt
          rw [ih (ℓ t).val (by omega) t rfl (by omega), zero_smul, map_zero]
        · exact absurd (hℓ heq) hts
        · rw [map_smul, hlow t (ℓ s) hgt, smul_zero]
      · intro h
        exact absurd (Finset.mem_univ s) h
  exact fun s hK => key _ s rfl hK

/-- A coordinate missed by every leading index vanishes once the lower coordinates vanish. -/
theorem coord_eq_zero_of_lead {ι : Type*} [Fintype ι] (coord : Fin n → V →ₗ[ZMod 2] ZMod 2)
    (y : ι → V) (ℓ : ι → Fin n) (hℓ : Function.Injective ℓ)
    (hlow : ∀ s k, k < ℓ s → coord k (y s) = 0) (hlead : ∀ s, coord (ℓ s) (y s) = 1)
    (a : ι → ZMod 2) (k0 : Fin n) (hk0 : ∀ s, ℓ s ≠ k0)
    (hw : ∀ k : Fin n, k < k0 → coord k (∑ s, a s • y s) = 0) :
    coord k0 (∑ s, a s • y s) = 0 := by
  have ha := coeff_eq_zero_of_lead coord y ℓ hℓ hlow hlead a k0.val
    (fun k hk => hw k (Fin.lt_def.2 hk))
  rw [map_sum]
  refine Finset.sum_eq_zero fun t _ => ?_
  rcases lt_or_gt_of_ne (hk0 t) with hlt | hgt
  · rw [ha t (Fin.lt_def.1 hlt), zero_smul, map_zero]
  · rw [map_smul, hlow t k0 hgt, smul_zero]

/-- A family with distinct leading indices is independent. -/
theorem linearIndependent_of_lead {ι : Type*} [Finite ι] (coord : Fin n → V →ₗ[ZMod 2] ZMod 2)
    (y : ι → V) (ℓ : ι → Fin n) (hℓ : Function.Injective ℓ)
    (hlow : ∀ s k, k < ℓ s → coord k (y s) = 0) (hlead : ∀ s, coord (ℓ s) (y s) = 1) :
    LinearIndependent (ZMod 2) y := by
  have := Fintype.ofFinite ι
  rw [Fintype.linearIndependent_iff]
  intro a ha s
  exact coeff_eq_zero_of_lead coord y ℓ hℓ hlow hlead a n (fun k _ => by rw [ha, map_zero]) s
    (ℓ s).isLt

end Lead

/-- **Rows adapted to one complete flag admit a hollow arrangement**, every `n`: each row `L i`, in
the order `ρ i`, is `b` up to adding to `b k` a vector of the span of the `b k'` with `k < k'`. -/
theorem hollowArrangement_of_flag {n : ℕ} (b : Fin n → Fin n → ZMod 2)
    (hb : LinearIndependent (ZMod 2) b) (L : Fin n → Fin n → Fin n → ZMod 2)
    (ρ : Fin n → Equiv.Perm (Fin n))
    (hL : ∀ i k, L i (ρ i k) - b k ∈ Submodule.span (ZMod 2) (b '' {k' | k < k'})) :
    HollowArrangement L := by
  classical
  have hsp : ⊤ ≤ Submodule.span (ZMod 2) (Set.range b) := by
    rw [hb.span_eq_top_of_card_eq_finrank' (by simp)]
  set bb := Module.Basis.mk hb hsp
  have hcb : ∀ k k', bb.coord k (b k') = if k' = k then 1 else 0 := fun _ _ =>
    Module.Basis.mk_coord_apply
  have hcspan : ∀ k j, k ≤ j → ∀ w ∈ Submodule.span (ZMod 2) (b '' {k' | j < k'}),
      bb.coord k w = 0 := by
    intro k j hkj w hw
    have hle : Submodule.span (ZMod 2) (b '' {k' | j < k'}) ≤ LinearMap.ker (bb.coord k) := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨k', hk', rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, hcb, if_neg]
      exact (lt_of_le_of_lt hkj hk').ne'
    exact hle hw
  have hlow : ∀ i j k, k < j → bb.coord k (L i (ρ i j)) = 0 := by
    intro i j k hkj
    have h := hcspan k j hkj.le _ (hL i j)
    rwa [map_sub, hcb, if_neg (ne_of_gt hkj), sub_zero] at h
  have hlead : ∀ i j, bb.coord j (L i (ρ i j)) = 1 := by
    intro i j
    have h := hcspan j j le_rfl _ (hL i j)
    rwa [map_sub, hcb, if_pos rfl, sub_eq_zero] at h
  let τ : Fin n → Equiv.Perm (Fin n) := fun i =>
    (Equiv.ofBijective (hollowArray i)
      (Finite.injective_iff_bijective.1 (hollowArray_injective i))).trans (ρ i)
  have hτ : ∀ i c, τ i c = ρ i (hollowArray i c) := fun i c => rfl
  refine ⟨τ, ?_, fun j => ?_, fun z hz => ?_⟩
  · refine linearIndependent_of_lead (fun k => bb.coord k) _ (fun i => i) (fun _ _ h => h)
      (fun i k hk => ?_) (fun i => ?_)
    · rw [hτ, hollowArray_self]
      exact hlow i i k hk
    · rw [hτ, hollowArray_self]
      exact hlead i i
  · refine linearIndependent_of_lead (fun k => bb.coord k) _ (fun s : {i // i ≠ j} =>
      hollowArray s.1 j) (fun s s' h => Subtype.ext (hollowArray_col j s.1 s'.1 s.2 s'.2 h))
      (fun s k hk => ?_) (fun s => ?_)
    · rw [hτ]
      exact hlow s.1 _ k hk
    · rw [hτ]
      exact hlead s.1 _
  · have hall : ∀ j : ℕ, ∀ k : Fin n, k.val = j → bb.coord k z = 0 := by
      intro j
      induction j using Nat.strong_induction_on with
      | _ j ih =>
        intro k hk
        obtain ⟨c, hc⟩ := hollowArray_miss k
        obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun (ZMod 2)).1 (hz c)
        rw [← ha]
        refine coord_eq_zero_of_lead (fun k => bb.coord k) (fun s : {i // i ≠ c} => L s.1 (τ s.1 c))
          (fun s => hollowArray s.1 c)
          (fun s s' h => Subtype.ext (hollowArray_col c s.1 s'.1 s.2 s'.2 h))
          (fun s k' hk' => ?_) (fun s => ?_) a k (fun s => hc s.1 s.2) (fun k' hk' => ?_)
        · rw [hτ]
          exact hlow s.1 _ k' hk'
        · rw [hτ]
          exact hlead s.1 _
        · rw [ha]
          exact ih k'.val (by rw [← hk]; exact Fin.lt_def.1 hk') k' rfl
    exact bb.forall_coord_eq_zero_iff.1 fun k => hall k.val k rfl

/-- Dropping the last coordinate of a unit vector of a first slot. -/
theorem init_single_castSucc {n : ℕ} (j : Fin n) :
    Fin.init (Pi.single (Fin.castSucc j) 1 : Fin (n + 1) → ZMod 2) = Pi.single j 1 := by
  funext k
  simp only [Fin.init, Pi.single_apply, Fin.castSucc_inj]

/-- Dropping the last coordinate of the last unit vector. -/
theorem init_single_last (n : ℕ) :
    Fin.init (Pi.single (Fin.last n) 1 : Fin (n + 1) → ZMod 2) = 0 := by
  funext k
  simp [Fin.init, Fin.castSucc_ne_last]

/-- **`R2'` on the frames adapted to one complete flag.** If every row `A i` of a frame of `n`
bases of `𝔽₂ⁿ⁺¹`, in the order `π i`, is `b` up to adding to `b k` a vector of the span of the
`b k'` with `k < k'`, some placement has independent column normals (the common vector is
`b (last)`). -/
theorem exists_columnNormal_of_flag {n : ℕ} (A : Fin n → Fin (n + 1) → Fin (n + 1) → ZMod 2)
    (b : Fin (n + 1) → Fin (n + 1) → ZMod 2) (hb : LinearIndependent (ZMod 2) b)
    (π : Fin n → Equiv.Perm (Fin (n + 1)))
    (hA : ∀ i k, A i (π i k) - b k ∈ Submodule.span (ZMod 2) (b '' {k' | k < k'})) :
    ∃ σ : Fin n → Equiv.Perm (Fin (n + 1)), LinearIndependent (ZMod 2) (columnNormal A σ) := by
  have hπ : ∀ i, A i (π i (Fin.last n)) = b (Fin.last n) := fun i => by
    have hle : Submodule.span (ZMod 2) (b '' {k' | Fin.last n < k'}) ≤ ⊥ := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨k', hk', rfl⟩
      exact absurd hk' (not_lt.2 (Fin.le_last k'))
    have h0 := hle (hA i (Fin.last n))
    rwa [Submodule.mem_bot, sub_eq_zero] at h0
  have hu : IsUnit (colMat b).det := isUnit_iff_ne_zero.2 (det_colMat_ne_zero hb)
  have hgb : ∀ k, (colMat b)⁻¹ *ᵥ b k = Pi.single k 1 := fun k => by
    rw [← colMat_mulVec_single b k, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hu,
      Matrix.one_mulVec]
  rw [exists_columnNormal_iff_hollowArrangement A (b (Fin.last n)) π hπ (colMat b)⁻¹
    (Matrix.isUnit_nonsing_inv_det _ hu).ne_zero (hgb _)]
  set T : (Fin (n + 1) → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2) :=
    (LinearMap.funLeft (ZMod 2) (ZMod 2) (Fin.castSucc : Fin n → Fin (n + 1))).comp
      (Matrix.mulVecLin (colMat b)⁻¹) with hTdef
  have hT : ∀ x, T x = Fin.init ((colMat b)⁻¹ *ᵥ x) := fun x => rfl
  have hstd := Pi.linearIndependent_single_one (Fin n) (ZMod 2)
  refine hollowArrangement_of_flag (fun k => Pi.single k 1) hstd _ (fun _ => Equiv.refl _)
    fun i k => ?_
  have hle : Submodule.span (ZMod 2) (b '' {k' | k.castSucc < k'}) ≤
      (Submodule.span (ZMod 2)
        ((fun k : Fin n => (Pi.single k (1 : ZMod 2))) '' {k'' | k < k''})).comap T := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨k', hk', rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, hT, hgb]
    by_cases hl : k' = Fin.last n
    · rw [hl, init_single_last]
      exact Submodule.zero_mem _
    · rw [← Fin.castSucc_castPred k' hl, init_single_castSucc]
      refine Submodule.subset_span ⟨k'.castPred hl, ?_, rfl⟩
      have hk'' : k.castSucc < (k'.castPred hl).castSucc := by
        rw [Fin.castSucc_castPred]
        exact hk'
      exact Fin.castSucc_lt_castSucc_iff.1 hk''
  have h1 := hle (hA i k.castSucc)
  rw [Submodule.mem_comap, map_sub, hT, hT, hgb, init_single_castSucc] at h1
  rw [Equiv.refl_apply]
  exact h1

end RotaBinary
