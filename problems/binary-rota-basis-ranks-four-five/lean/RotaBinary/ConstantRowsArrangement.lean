import RotaBinary.HollowArrangement

/-!
# Frames whose rows are one basis but one row

Let `n - 1` rows of a frame of `n` bases of `𝔽₂ⁿ⁺¹` be one basis `b`, each in its own order, and
let the remaining row `i0` be any basis. In the coordinates of `b` the row `i0` is an invertible
matrix `C` over `𝔽₂`. Some bijection `f` meets only ones of `C` along `s ↦ (s, f s)` and meets a
zero along `s ↦ (s + 1, f s)`: otherwise the ones along `f` would move with the shift, one cycle
of all indices, and `C` would be the all-ones matrix. Row `i0` puts its vector `f c` in column
`c`, row `i ≠ i0` puts `b (c + r i)` with steps `r i ∈ {2, …, n}`; column `c` lies in the kernel
of the form `x ↦ C (c + 1) (f c) x_c + x_{c + 1}`, so a vector in all spans vanishes from the zero
of `C (· + 1) (f ·)` onwards around the cycle.

* **`exists_perm_ones_shift_zero`**: the support cycle law.
* **`exists_columnNormal_of_rows_eq_but_one`**: `R2'` on these frames, every `n`.
* **`exists_columnNormal_of_modCommon_rows_eq_but_one`**: rows holding a common vector and equal
  modulo it but one row.
* **`hollowArrangement_of_rows_eq_but_one`**, **`hollowArrangement_of_modCommon_rows_eq_but_one`**:
  hollow arrangements of `n` bases of `𝔽₂ⁿ` all equal (modulo a common vector) but one.
* **`rows_eq_but_one_snoc_grid`**: every last basis completes such a frame to a grid.

## decide sites

None.
-/

set_option autoImplicit false

namespace RotaBinary

open Matrix Finset

/-- The value of `1` in `Fin (n + 1)` for `n ≥ 1`. -/
theorem val_one_of_one_le {n : ℕ} (hn : 1 ≤ n) : ((1 : Fin (n + 1)) : ℕ) = 1 := by
  rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]

/-- **Support cycle.** For an invertible matrix `M` over `𝔽₂` of order at least two some bijection
`f` has `M s (f s) = 1` for every `s` and `M (s + 1) (f s) = 0` for some `s`. -/
theorem exists_perm_ones_shift_zero {n : ℕ} (hn : 1 ≤ n)
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) (ZMod 2)) (hM : M.det ≠ 0) :
    ∃ f : Equiv.Perm (Fin (n + 1)), (∀ s, M s (f s) = 1) ∧ ∃ s, M (s + 1) (f s) = 0 := by
  classical
  have hM' := hM
  rw [Matrix.det_apply] at hM'
  obtain ⟨π, -, hπ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hM'
  have hπ1 : ∀ i, M (π i) i = 1 := by
    intro i
    refine zmod_two_eq_one_of_ne_zero _ fun h0 => hπ ?_
    rw [Units.smul_def]
    exact smul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ i) h0)
  have hg : ∀ s, M s (π.symm s) = 1 := fun s => by
    have h := hπ1 (π.symm s)
    rwa [Equiv.apply_symm_apply] at h
  by_contra hno
  push Not at hno
  have hall : ∀ k : Fin (n + 1), ∀ s, M s (π.symm (s - k)) = 1 := by
    intro k
    induction k using Fin.induction with
    | zero => simpa using hg
    | succ k ih =>
      intro s
      have h1 := hno ((Equiv.subRight k.castSucc).trans π.symm) ih (s - 1)
      have h2 : M (s - 1 + 1) (π.symm (s - 1 - k.castSucc)) = 1 :=
        zmod_two_eq_one_of_ne_zero _ h1
      have e : s - 1 - k.castSucc = s - k.succ := by
        rw [← Fin.coeSucc_eq_succ, sub_sub, add_comm (1 : Fin (n + 1))]
      rwa [sub_add_cancel, e] at h2
  have hone : ∀ s t, M s t = 1 := by
    intro s t
    have h := hall (s - π t) s
    rwa [sub_sub_cancel, Equiv.symm_apply_apply] at h
  have h01 : (0 : Fin (n + 1)) ≠ 1 := fun h => by
    have hv := congrArg Fin.val h
    rw [Fin.val_zero, val_one_of_one_le hn] at hv
    exact absurd hv (by omega)
  exact hM (Matrix.det_zero_of_row_eq h01 (funext fun t => by rw [hone, hone]))

/-- **Rows equal to the coordinate basis but one.** If every row `i ≠ i0` of `A` is the coordinate
basis in the order `π i` and the row `i0` is any basis, some placement has independent column
normals. -/
theorem exists_columnNormal_of_single_but_one {n : ℕ}
    (A : Fin n → Fin (n + 1) → Fin (n + 1) → ZMod 2) (i0 : Fin n)
    (π : Fin n → Equiv.Perm (Fin (n + 1)))
    (hA : ∀ i, i ≠ i0 → ∀ k, A i (π i k) = Pi.single k 1)
    (hA0 : LinearIndependent (ZMod 2) (A i0)) :
    ∃ σ : Fin n → Equiv.Perm (Fin (n + 1)), LinearIndependent (ZMod 2) (columnNormal A σ) := by
  classical
  have hn : 1 ≤ n := Fin.pos i0
  obtain ⟨f, hf1, s0, hs0⟩ :=
    exists_perm_ones_shift_zero hn (colMat (A i0)) (det_colMat_ne_zero hA0)
  have hf : ∀ s, A i0 (f s) s = 1 := fun s => hf1 s
  have hf0 : A i0 (f s0) (s0 + 1) = 0 := hs0
  obtain ⟨z0, hz0⟩ : ∃ z : Fin n, (z : ℕ) = 0 := ⟨⟨0, hn⟩, rfl⟩
  set r : Fin n → Fin (n + 1) := fun i => (Equiv.swap i0 z0 i).succ with hrdef
  have hr0 : ∀ i, r i ≠ 0 := fun i => Fin.succ_ne_zero _
  have hr1 : ∀ i, i ≠ i0 → r i ≠ 1 := fun i hi h => by
    have hv := congrArg Fin.val h
    have hs : (r i : ℕ) = (Equiv.swap i0 z0 i : ℕ) + 1 := Fin.val_succ _
    rw [hs, val_one_of_one_le hn] at hv
    have hz : Equiv.swap i0 z0 i = z0 := Fin.ext (by rw [hz0]; omega)
    exact hi ((Equiv.swap_apply_eq_iff.1 hz).trans (Equiv.swap_apply_right i0 z0))
  have hrinj : ∀ i j, r i = r j → i = j := fun i j h =>
    (Equiv.swap i0 z0).injective (Fin.succ_injective _ h)
  have hne0 : ∀ i c, c + r i ≠ c := fun i c h =>
    hr0 i (add_left_cancel (h.trans (add_zero c).symm))
  have hne1 : ∀ i, i ≠ i0 → ∀ c, c + r i ≠ c + 1 := fun i hi c h =>
    hr1 i hi (add_left_cancel h)
  have hneij : ∀ i j c, i ≠ j → c + r i ≠ c + r j := fun i j c hij h =>
    hij (hrinj i j (add_left_cancel h))
  set σ : Fin n → Equiv.Perm (Fin (n + 1)) := fun i =>
    if i = i0 then f else (Equiv.addRight (r i)).trans (π i) with hσdef
  set x : Fin n → Fin (n + 1) → Fin (n + 1) → ZMod 2 := fun i c =>
    if i = i0 then A i0 (f c) else Pi.single (c + r i) 1 with hxdef
  have hx : ∀ i c, A i (σ i c) = x i c := by
    intro i c
    by_cases hi : i = i0
    · subst hi
      simp only [hσdef, hxdef, if_pos rfl]
    · simp only [hσdef, hxdef, if_neg hi, Equiv.trans_apply, Equiv.coe_addRight]
      exact hA i hi _
  have hx0 : ∀ c, x i0 c = A i0 (f c) := fun c => by simp only [hxdef, if_pos rfl]
  have hxi : ∀ i, i ≠ i0 → ∀ c, x i c = Pi.single (c + r i) 1 := fun i hi c => by
    simp only [hxdef, if_neg hi]
  have hcol : ∀ c, (fun i => A i (σ i c)) = fun i => x i c := fun c => funext fun i => hx i c
  refine ⟨σ, (linearIndependent_columnNormal_iff A σ).2 ⟨fun c => ?_, fun z hz => ?_⟩⟩
  · rw [hcol, Fintype.linearIndependent_iff]
    intro l hl
    have hev : ∀ t, ∑ i, l i * x i c t = 0 := fun t => by
      have h := congrFun hl t
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using h
    have hl0 : l i0 = 0 := by
      have h := hev c
      rw [Finset.sum_eq_single i0 (fun j _ hj => by
          rw [hxi j hj, Pi.single_eq_of_ne (Ne.symm (hne0 j c)), mul_zero])
        (fun h => absurd (Finset.mem_univ i0) h), hx0, hf, mul_one] at h
      exact h
    intro i
    by_cases hi : i = i0
    · rw [hi]
      exact hl0
    · have h := hev (c + r i)
      rw [Finset.sum_eq_single i (fun j _ hj => by
          by_cases hj0 : j = i0
          · rw [hj0, hl0, zero_mul]
          · rw [hxi j hj0, Pi.single_eq_of_ne (hneij i j c (Ne.symm hj)), mul_zero])
        (fun h => absurd (Finset.mem_univ i) h), hxi i hi, Pi.single_eq_same, mul_one] at h
      exact h
  · set φ : Fin (n + 1) → (Fin (n + 1) → ZMod 2) →ₗ[ZMod 2] ZMod 2 := fun c =>
      A i0 (f c) (c + 1) • LinearMap.proj c + LinearMap.proj (c + 1) with hφdef
    have hφ : ∀ c y, φ c y = A i0 (f c) (c + 1) * y c + y (c + 1) := fun c y => by
      simp only [hφdef, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.proj_apply,
        smul_eq_mul]
    have hker : ∀ c, Submodule.span (ZMod 2) (Set.range fun i => A i (σ i c)) ≤
        LinearMap.ker (φ c) := fun c => by
      refine Submodule.span_le.2 (Set.range_subset_iff.2 fun i => ?_)
      rw [SetLike.mem_coe, LinearMap.mem_ker, hφ, hx]
      by_cases hi : i = i0
      · rw [hi, hx0, hf, mul_one, CharTwo.add_self_eq_zero]
      · rw [hxi i hi, Pi.single_eq_of_ne (Ne.symm (hne0 i c)),
          Pi.single_eq_of_ne (Ne.symm (hne1 i hi c)), mul_zero, add_zero]
    have hz' : ∀ c, A i0 (f c) (c + 1) * z c + z (c + 1) = 0 := fun c => by
      rw [← hφ]
      exact LinearMap.mem_ker.1 (hker c (hz c))
    have hstep : ∀ c, z c = 0 → z (c + 1) = 0 := fun c h => by
      have h' := hz' c
      rwa [h, mul_zero, zero_add] at h'
    have hall : ∀ k : Fin (n + 1), z (s0 + 1 + k) = 0 := by
      intro k
      induction k using Fin.induction with
      | zero =>
        have h' := hz' s0
        rw [hf0, zero_mul, zero_add] at h'
        rwa [add_zero]
      | succ k ih =>
        rw [← Fin.coeSucc_eq_succ, ← add_assoc]
        exact hstep _ ih
    funext t
    have h := hall (t - (s0 + 1))
    have e : s0 + 1 + (t - (s0 + 1)) = t := by abel
    rwa [e] at h

/-- **Rows equal to one basis but one row.** If every row `i ≠ i0` of `A` is the basis `b` in the
order `π i` and the row `i0` is any basis, some placement has independent column normals. -/
theorem exists_columnNormal_of_rows_eq_but_one {n : ℕ}
    (A : Fin n → Fin (n + 1) → Fin (n + 1) → ZMod 2) (i0 : Fin n)
    (b : Fin (n + 1) → Fin (n + 1) → ZMod 2) (hb : LinearIndependent (ZMod 2) b)
    (π : Fin n → Equiv.Perm (Fin (n + 1))) (hA : ∀ i, i ≠ i0 → ∀ k, A i (π i k) = b k)
    (hA0 : LinearIndependent (ZMod 2) (A i0)) :
    ∃ σ : Fin n → Equiv.Perm (Fin (n + 1)), LinearIndependent (ZMod 2) (columnNormal A σ) := by
  have hunit : IsUnit (colMat b).det := isUnit_iff_ne_zero.2 (det_colMat_ne_zero hb)
  have hcoord : ∀ k, (colMat b)⁻¹ *ᵥ b k = Pi.single k 1 := fun k => by
    rw [← colMat_mulVec_single b k, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit,
      Matrix.one_mulVec]
  have hP : ((colMat b)⁻¹).det ≠ 0 := (Matrix.isUnit_nonsing_inv_det _ hunit).ne_zero
  have hker : LinearMap.ker (Matrix.mulVecLin (colMat b)⁻¹) = ⊥ :=
    Matrix.ker_mulVecLin_eq_bot_iff.2 fun v hv => Matrix.eq_zero_of_mulVec_eq_zero hP hv
  have h0 := hA0.map' (Matrix.mulVecLin (colMat b)⁻¹) hker
  have e : (⇑(Matrix.mulVecLin (colMat b)⁻¹) ∘ A i0) = fun k => (colMat b)⁻¹ *ᵥ A i0 k :=
    funext fun k => by rw [Function.comp_apply, Matrix.mulVecLin_apply]
  rw [e] at h0
  obtain ⟨σ, hσ⟩ := exists_columnNormal_of_single_but_one (fun i k => (colMat b)⁻¹ *ᵥ A i k) i0
    π (fun i hi k => by
      show (colMat b)⁻¹ *ᵥ A i (π i k) = Pi.single k 1
      rw [hA i hi k, hcoord]) h0
  exact ⟨σ, linearIndependent_columnNormal_of_mulVec A σ (colMat b)⁻¹ hP hσ⟩

/-- **Rows equal modulo a common vector but one row.** If every row of `A` holds `v` at the slot
`κ i`, every row `i ≠ i0` is, modulo `v`, the basis `b` in the order `π i`, and the row `i0` is
any basis, some placement has independent column normals. -/
theorem exists_columnNormal_of_modCommon_rows_eq_but_one {n : ℕ}
    (A : Fin n → Fin (n + 1) → Fin (n + 1) → ZMod 2) (i0 : Fin n)
    (b : Fin (n + 1) → Fin (n + 1) → ZMod 2) (hb : LinearIndependent (ZMod 2) b)
    (π : Fin n → Equiv.Perm (Fin (n + 1))) (v : Fin (n + 1) → ZMod 2) (κ : Fin n → Fin (n + 1))
    (hκ : ∀ i, A i (κ i) = v) (hbκ : ∀ i, i ≠ i0 → b (π i (κ i)) = v)
    (ε : Fin n → Fin (n + 1) → ZMod 2)
    (hε : ∀ i, i ≠ i0 → ∀ k, A i k = b (π i k) + ε i k • v)
    (hA0 : LinearIndependent (ZMod 2) (A i0)) :
    ∃ σ : Fin n → Equiv.Perm (Fin (n + 1)), LinearIndependent (ZMod 2) (columnNormal A σ) := by
  classical
  set A' : Fin n → Fin (n + 1) → Fin (n + 1) → ZMod 2 := fun i k =>
    if i = i0 then A i0 k else b (π i k) with hA'def
  obtain ⟨σ, hσ⟩ := exists_columnNormal_of_rows_eq_but_one A' i0 b hb (fun i => (π i).symm)
    (fun i hi k => by simp only [hA'def, if_neg hi, Equiv.apply_symm_apply])
    (by
      have e : A' i0 = A i0 := funext fun k => if_pos rfl
      rw [e]
      exact hA0)
  refine ⟨σ, linearIndependent_columnNormal_of_modCommon A' A v κ (fun i => ?_) hκ
    (fun i k => if i = i0 then 0 else ε i k) (fun i k => ?_) σ hσ⟩
  · by_cases hi : i = i0
    · simp only [hA'def, if_pos hi]
      rw [hi]
      exact hκ i0
    · simp only [hA'def, if_neg hi]
      exact hbκ i hi
  · by_cases hi : i = i0
    · simp only [hA'def, if_pos hi, zero_smul, add_zero]
      rw [hi]
    · simp only [hA'def, if_neg hi]
      exact hε i hi k

/-- **Hollow arrangements of bases all equal but one.** If `n - 1` of the bases `L i` of `𝔽₂ⁿ` are
one basis `b` in any orders, the bases admit a hollow arrangement. -/
theorem hollowArrangement_of_rows_eq_but_one {n : ℕ} (L : Fin n → Fin n → Fin n → ZMod 2)
    (i0 : Fin n) (b : Fin n → Fin n → ZMod 2) (hb : LinearIndependent (ZMod 2) b)
    (ρ : Fin n → Equiv.Perm (Fin n)) (hL : ∀ i, i ≠ i0 → ∀ k, L i (ρ i k) = b k)
    (hL0 : LinearIndependent (ZMod 2) (L i0)) : HollowArrangement L := by
  rw [← exists_columnNormal_liftFrame_iff]
  refine exists_columnNormal_of_rows_eq_but_one (liftFrame L) i0 (liftFrame (fun _ => b) i0)
    ((linearIndependent_liftFrame _ i0).2 hb) (fun i => permSnoc (ρ i)) (fun i hi k => ?_)
    ((linearIndependent_liftFrame L i0).2 hL0)
  refine Fin.lastCases ?_ (fun j => ?_) k
  · simp only [permSnoc_last, liftFrame_last]
  · simp only [permSnoc_castSucc, liftFrame_castSucc, hL i hi j]

/-- **Hollow arrangements of bases with a common vector, all equal modulo it but one.** If every
`L i` holds `w` at the slot `κ i` and every `L i` with `i ≠ i0` is, modulo `w`, the basis `b`
in the order `ρ i`, the bases admit a hollow arrangement. -/
theorem hollowArrangement_of_modCommon_rows_eq_but_one {n : ℕ}
    (L : Fin n → Fin n → Fin n → ZMod 2) (i0 : Fin n) (b : Fin n → Fin n → ZMod 2)
    (hb : LinearIndependent (ZMod 2) b) (ρ : Fin n → Equiv.Perm (Fin n)) (w : Fin n → ZMod 2)
    (κ : Fin n → Fin n) (hκ : ∀ i, L i (κ i) = w) (hbκ : ∀ i, i ≠ i0 → b (ρ i (κ i)) = w)
    (ε : Fin n → Fin n → ZMod 2) (hε : ∀ i, i ≠ i0 → ∀ k, L i k = b (ρ i k) + ε i k • w)
    (hL0 : LinearIndependent (ZMod 2) (L i0)) : HollowArrangement L := by
  rw [← exists_columnNormal_liftFrame_iff]
  refine exists_columnNormal_of_modCommon_rows_eq_but_one (liftFrame L) i0
    (liftFrame (fun _ => b) i0) ((linearIndependent_liftFrame _ i0).2 hb)
    (fun i => permSnoc (ρ i)) (padLast n w) (fun i => (κ i).castSucc) (fun i => ?_)
    (fun i hi => ?_) (fun i k => Fin.lastCases (motive := fun _ => ZMod 2) 0 (ε i) k)
    (fun i hi k => ?_) ((linearIndependent_liftFrame L i0).2 hL0)
  · rw [liftFrame_castSucc, hκ]
  · rw [permSnoc_castSucc, liftFrame_castSucc, hbκ i hi]
  · refine Fin.lastCases ?_ (fun j => ?_) k
    · simp only [permSnoc_last, liftFrame_last, Fin.lastCases_last, zero_smul, add_zero]
    · rw [permSnoc_castSucc, liftFrame_castSucc, liftFrame_castSucc, Fin.lastCases_castSucc,
        hε i hi j, map_add, map_smul]

/-- Every basis of `𝔽₂ⁿ⁺¹` as a last row completes a frame whose rows are one basis but one row
to a grid whose columns are bases (`exists_matching_of_normals`). -/
theorem rows_eq_but_one_snoc_grid {n : ℕ} (A : Fin n → Fin (n + 1) → Fin (n + 1) → ZMod 2)
    (i0 : Fin n) (b : Fin (n + 1) → Fin (n + 1) → ZMod 2) (hb : LinearIndependent (ZMod 2) b)
    (π : Fin n → Equiv.Perm (Fin (n + 1))) (hA : ∀ i, i ≠ i0 → ∀ k, A i (π i k) = b k)
    (hA0 : LinearIndependent (ZMod 2) (A i0)) (B : Fin (n + 1) → Fin (n + 1) → ZMod 2)
    (hB : LinearIndependent (ZMod 2) B) :
    ∃ (σ : Fin n → Equiv.Perm (Fin (n + 1))) (τ : Equiv.Perm (Fin (n + 1))), ∀ c,
      LinearIndependent (ZMod 2) (Fin.snoc (α := fun _ => Fin (n + 1) → ZMod 2)
        (fun i => A i (σ i c)) (B (τ c))) := by
  obtain ⟨σ, hσ⟩ := exists_columnNormal_of_rows_eq_but_one A i0 b hb π hA hA0
  obtain ⟨τ, hτ⟩ := exists_matching_of_normals A σ hσ B hB
  exact ⟨σ, τ, hτ⟩

end RotaBinary
