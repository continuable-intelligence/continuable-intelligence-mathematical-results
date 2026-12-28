import RotaBinary.KFreeDesign

/-!
# `k` free rows by designs

If every row of a frame of `n` bases of `𝔽₂^(n+1)` outside the image of an injective
`e : Fin k → Fin n` is one basis `b`, in any orders, and a design for `k` free rows exists at order
`n + 1`, then some placement has independent column normals
(`exists_columnNormal_of_rows_eq_but_free`). The background rows are placed on the sets `S c` of
the design by the splitting of a regular relation into permutations (`exists_perms_of_regular`),
and the coordinate criterion turns the design into independent normals.

With the ladder `kFree_of_r2'_dvd`: three free rows for every `n` with `4 ∣ n + 1`, from
`r2'_three` (`exists_columnNormal_of_rows_eq_but_three`), and `k` free rows for every `n` with
`k + 1 ∣ n + 1` from `R2' k` (`exists_columnNormal_of_r2'_dvd`).
-/

set_option autoImplicit false

namespace RotaBinary

open Matrix Finset

/-- `k` free rows over the coordinate background. -/
theorem exists_columnNormal_of_single_but_free {n k : ℕ} (hk : KFree k (Fin (n + 1)))
    (A : Fin n → Fin (n + 1) → Fin (n + 1) → ZMod 2) (e : Fin k → Fin n)
    (he : Function.Injective e) (π : Fin n → Equiv.Perm (Fin (n + 1)))
    (hA : ∀ i, (∀ j, e j ≠ i) → ∀ t, A i (π i t) = Pi.single t 1)
    (hAe : ∀ j, LinearIndependent (ZMod 2) (A (e j))) :
    ∃ σ : Fin n → Equiv.Perm (Fin (n + 1)), LinearIndependent (ZMod 2) (columnNormal A σ) := by
  obtain ⟨S, f, g, hg, hgS, hgu, hS, hT, hcol⟩ :=
    hk (fun j => A (e j)) fun j => (linearIndependent_iff_det_ne_zero (A (e j))).1 (hAe j)
  have hSd : ∀ c, (S c).card = n - k := fun c => by
    have h := hS c
    rw [Fintype.card_fin] at h
    omega
  have hTd : ∀ t, (Finset.univ.filter fun c => t ∈ S c).card = n - k := fun t => by
    have h := hT t
    rw [Fintype.card_fin] at h
    omega
  obtain ⟨ρ, hρS, hρi⟩ := exists_perms_of_regular (n - k) S hSd hTd
  obtain ⟨R, hR⟩ : ∃ R : Finset (Fin n), R = Finset.univ.image e := ⟨_, rfl⟩
  have hmemR : ∀ i, i ∈ R ↔ ∃ j, e j = i := fun i => by
    rw [hR]
    simp
  have hRc : R.card = k := by
    rw [hR, Finset.card_image_of_injective _ he, Finset.card_univ, Fintype.card_fin]
  have hB : Fintype.card {i : Fin n // i ∉ R} = n - k := by
    rw [Fintype.card_subtype]
    have hfil : (Finset.univ.filter fun i : Fin n => i ∉ R) = Rᶜ := by
      ext i
      simp
    rw [hfil, Finset.card_compl, Fintype.card_fin, hRc]
  let r : {i : Fin n // i ∉ R} ≃ Fin (n - k) := Fintype.equivFinOfCardEq hB
  let σ : Fin n → Equiv.Perm (Fin (n + 1)) := fun i =>
    if h : i ∈ R then f (Classical.choose ((hmemR i).1 h)) else π i * ρ (r ⟨i, h⟩)
  have hσe : ∀ j, σ (e j) = f j := by
    intro j
    have hm : e j ∈ R := (hmemR _).2 ⟨j, rfl⟩
    have hc := Classical.choose_spec ((hmemR (e j)).1 hm)
    simp only [σ, dif_pos hm]
    exact congrArg f (he hc)
  have hAB : ∀ i (h : i ∉ R) c, A i (σ i c) = Pi.single (ρ (r ⟨i, h⟩) c) 1 := by
    intro i h c
    have hσb : σ i = π i * ρ (r ⟨i, h⟩) := by simp only [σ, dif_neg h]
    rw [hσb, Equiv.Perm.mul_apply, hA i fun j hj => h ((hmemR i).2 ⟨j, hj⟩)]
  refine ⟨σ, (linearIndependent_columnNormal_iff_coord A σ).2 ⟨fun c => ?_, g, hg, fun i c => ?_⟩⟩
  · rw [Fintype.linearIndependent_iff]
    intro w hw
    have hcoord : ∀ t, ∑ i, w i * A i (σ i c) t = 0 := fun t => by
      have h := congrFun hw t
      rw [Finset.sum_apply] at h
      simpa using h
    have hbg : ∀ i (h : i ∉ R) t, t ∉ S c → A i (σ i c) t = 0 := by
      intro i h t ht
      rw [hAB i h c, Pi.single_eq_of_ne]
      intro htt
      exact ht (by rw [htt]; exact hρS _ c)
    have hfree : ∀ t, t ∉ S c →
        ∑ i, w i * A i (σ i c) t = ∑ j, w (e j) * A (e j) (f j c) t := by
      intro t ht
      rw [← Finset.sum_subset (Finset.subset_univ R)
        (fun i _ hi => by rw [hbg i hi t ht, mul_zero]), hR,
        Finset.sum_image fun x _ y _ hxy => he hxy]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hσe j]
    have hx : (fun j => w (e j)) = 0 := hcol c (fun j => w (e j)) fun t ht => by
      have h := hcoord t
      rw [hfree t ht] at h
      exact h
    have hwe : ∀ j, w (e j) = 0 := fun j => congrFun hx j
    intro i
    by_cases hi : i ∈ R
    · obtain ⟨j, rfl⟩ := (hmemR i).1 hi
      exact hwe j
    have h := hcoord (ρ (r ⟨i, hi⟩) c)
    rw [Finset.sum_eq_single i] at h
    · rw [hAB i hi c, Pi.single_eq_same, mul_one] at h
      exact h
    · intro i' _ hi'
      by_cases hi'R : i' ∈ R
      · obtain ⟨j, rfl⟩ := (hmemR i').1 hi'R
        rw [hwe j, zero_mul]
      rw [hAB i' hi'R c, Pi.single_eq_of_ne, mul_zero]
      intro heq
      exact hi' (congrArg Subtype.val (r.injective (hρi c heq))).symm
    · intro h'
      exact absurd (Finset.mem_univ _) h'
  · by_cases hi : i ∈ R
    · obtain ⟨j, rfl⟩ := (hmemR i).1 hi
      rw [hσe j]
      exact hgu j c
    rw [hAB i hi c, mulVec_single_one]
    exact hgS c _ (hρS _ c)

/-- **`k` free rows.** If every row of `A` outside the image of `e` is the basis `b` in the order
`π i`, the rows `e j` are any bases, and a design for `k` free rows exists at order `n + 1`, some
placement has independent column normals. -/
theorem exists_columnNormal_of_rows_eq_but_free {n k : ℕ} (hk : KFree k (Fin (n + 1)))
    (A : Fin n → Fin (n + 1) → Fin (n + 1) → ZMod 2) (e : Fin k → Fin n)
    (he : Function.Injective e) (b : Fin (n + 1) → Fin (n + 1) → ZMod 2)
    (hb : LinearIndependent (ZMod 2) b) (π : Fin n → Equiv.Perm (Fin (n + 1)))
    (hA : ∀ i, (∀ j, e j ≠ i) → ∀ t, A i (π i t) = b t)
    (hAe : ∀ j, LinearIndependent (ZMod 2) (A (e j))) :
    ∃ σ : Fin n → Equiv.Perm (Fin (n + 1)), LinearIndependent (ZMod 2) (columnNormal A σ) := by
  have hunit : IsUnit (colMat b).det := isUnit_iff_ne_zero.2 (det_colMat_ne_zero hb)
  have hcoord : ∀ t, (colMat b)⁻¹ *ᵥ b t = Pi.single t 1 := fun t => by
    rw [← colMat_mulVec_single b t, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit,
      Matrix.one_mulVec]
  have hP : ((colMat b)⁻¹).det ≠ 0 := (Matrix.isUnit_nonsing_inv_det _ hunit).ne_zero
  have hker : LinearMap.ker (Matrix.mulVecLin (colMat b)⁻¹) = ⊥ :=
    Matrix.ker_mulVecLin_eq_bot_iff.2 fun v hv => Matrix.eq_zero_of_mulVec_eq_zero hP hv
  have hmap : ∀ i, LinearIndependent (ZMod 2) (A i) →
      LinearIndependent (ZMod 2) (fun t => (colMat b)⁻¹ *ᵥ A i t) := by
    intro i hi
    have h0 := hi.map' (Matrix.mulVecLin (colMat b)⁻¹) hker
    have e' : (⇑(Matrix.mulVecLin (colMat b)⁻¹) ∘ A i) = fun t => (colMat b)⁻¹ *ᵥ A i t :=
      funext fun t => by rw [Function.comp_apply, Matrix.mulVecLin_apply]
    rw [e'] at h0
    exact h0
  obtain ⟨σ, hσ⟩ := exists_columnNormal_of_single_but_free hk
    (fun i t => (colMat b)⁻¹ *ᵥ A i t) e he π (fun i hi t => by
      show (colMat b)⁻¹ *ᵥ A i (π i t) = Pi.single t 1
      rw [hA i hi t, hcoord]) fun j => hmap (e j) (hAe j)
  exact ⟨σ, linearIndependent_columnNormal_of_mulVec A σ (colMat b)⁻¹ hP hσ⟩

/-- **The ladder on frames.** With `R2' k`, every frame whose rows outside `k` free rows are one
basis `b`, in any orders, has a placement with independent column normals when `k + 1 ∣ n + 1`. -/
theorem exists_columnNormal_of_r2'_dvd {n k : ℕ} (h : R2' k) (hn : (k + 1) ∣ (n + 1))
    (A : Fin n → Fin (n + 1) → Fin (n + 1) → ZMod 2) (e : Fin k → Fin n)
    (he : Function.Injective e) (b : Fin (n + 1) → Fin (n + 1) → ZMod 2)
    (hb : LinearIndependent (ZMod 2) b) (π : Fin n → Equiv.Perm (Fin (n + 1)))
    (hA : ∀ i, (∀ j, e j ≠ i) → ∀ t, A i (π i t) = b t)
    (hAe : ∀ j, LinearIndependent (ZMod 2) (A (e j))) :
    ∃ σ : Fin n → Equiv.Perm (Fin (n + 1)), LinearIndependent (ZMod 2) (columnNormal A σ) :=
  exists_columnNormal_of_rows_eq_but_free (kFree_of_r2'_dvd h hn (Nat.succ_pos n)) A e he b hb π
    hA hAe

/-- **Three free rows.** If every row of `A` outside the image of `e : Fin 3 → Fin n` is the basis
`b` in the order `π i` and the rows `e j` are any bases, some placement has independent column
normals, for every `n` with `4 ∣ n + 1`. -/
theorem exists_columnNormal_of_rows_eq_but_three {n : ℕ} (hn : 4 ∣ n + 1)
    (A : Fin n → Fin (n + 1) → Fin (n + 1) → ZMod 2) (e : Fin 3 → Fin n)
    (he : Function.Injective e) (b : Fin (n + 1) → Fin (n + 1) → ZMod 2)
    (hb : LinearIndependent (ZMod 2) b) (π : Fin n → Equiv.Perm (Fin (n + 1)))
    (hA : ∀ i, (∀ j, e j ≠ i) → ∀ t, A i (π i t) = b t)
    (hAe : ∀ j, LinearIndependent (ZMod 2) (A (e j))) :
    ∃ σ : Fin n → Equiv.Perm (Fin (n + 1)), LinearIndependent (ZMod 2) (columnNormal A σ) :=
  exists_columnNormal_of_r2'_dvd r2'_three hn A e he b hb π hA hAe

end RotaBinary
