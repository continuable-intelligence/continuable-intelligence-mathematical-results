import RotaBinary.ChainArrangement

/-!
# Two free rows, the second of band shape

Let `n - 2` rows of a frame of `n` bases of `𝔽₂ⁿ⁺¹` be one basis `b`, each in its own order, let
row `i0` be any basis, and let row `i1`, in the coordinates of `b` and some order `f'`, have the
window shape `1, x c, x c * x (c + 1)` on the coordinates `c, c + 1, c + 2` of its entry `f' c`,
with `x s1 = 0` for one `s1`. Row `i ∉ {i0, i1}` puts `e (c + r i)` with steps `r i ∈ {3, …, n}`
in column `c`, row `i1` puts its entry `f' c`. The forms `x c • e*_c + e*_{c+1}` and the next one
vanish on column `c` without row `i0`, so the rows other than `i0` form a chain of the cyclic
bidiagonal matrix `bidiag x`, invertible by `bidiag_det_ne_zero`, and the chain law
`exists_columnNormal_of_chain` places row `i0`.

* **`exists_columnNormal_of_single_but_two_band`**: coordinate form.
* **`exists_columnNormal_of_rows_eq_but_two_band`**: any basis `b`.
* **`exists_columnNormal_of_single_but_two_zero_band`**: the instance `x = 0`, unit diagonal and
  zero first and second cyclic subdiagonals.

## decide sites

None.
-/

set_option autoImplicit false

namespace RotaBinary

open Matrix Finset

/-- **Two free rows, coordinate form.** If every row `i ∉ {i0, i1}` of `A` is the coordinate basis
in the order `π i`, row `i0` is any basis and row `i1` in the order `f'` has the window shape
`1, x c, x c * x (c + 1)` on `c, c + 1, c + 2` with one `x s1 = 0`, some placement has
independent column normals. -/
theorem exists_columnNormal_of_single_but_two_band {n : ℕ}
    (A : Fin n → Fin (n + 1) → Fin (n + 1) → ZMod 2) (i0 i1 : Fin n) (h10 : i1 ≠ i0)
    (π : Fin n → Equiv.Perm (Fin (n + 1)))
    (hA : ∀ i, i ≠ i0 → i ≠ i1 → ∀ k, A i (π i k) = Pi.single k 1)
    (hA0 : LinearIndependent (ZMod 2) (A i0))
    (f' : Equiv.Perm (Fin (n + 1))) (x : Fin (n + 1) → ZMod 2) (s1 : Fin (n + 1))
    (hx : x s1 = 0) (hw0 : ∀ c, A i1 (f' c) c = 1) (hw1 : ∀ c, A i1 (f' c) (c + 1) = x c)
    (hw2 : ∀ c, A i1 (f' c) (c + 1 + 1) = x c * x (c + 1)) :
    ∃ σ : Fin n → Equiv.Perm (Fin (n + 1)), LinearIndependent (ZMod 2) (columnNormal A σ) := by
  classical
  have hn2 : 2 ≤ n := by
    have h := Fin.val_injective.ne h10
    have := i0.isLt
    have := i1.isLt
    omega
  obtain ⟨z0, hz0⟩ : ∃ z : Fin n, (z : ℕ) = 0 := ⟨⟨0, by omega⟩, rfl⟩
  obtain ⟨z1, hz1⟩ : ∃ z : Fin n, (z : ℕ) = 1 := ⟨⟨1, by omega⟩, rfl⟩
  have hz01 : z0 ≠ z1 := fun h => by
    have := congrArg Fin.val h
    omega
  set j1 : Fin n := Equiv.swap i0 z0 i1 with hj1def
  have hj1 : z0 ≠ j1 := fun h => by
    have h' : Equiv.swap i0 z0 i1 = z0 := h.symm
    rw [Equiv.swap_apply_eq_iff, Equiv.swap_apply_right] at h'
    exact h10 h'
  set τ : Equiv.Perm (Fin n) := (Equiv.swap i0 z0).trans (Equiv.swap j1 z1) with hτdef
  have hτ0 : τ i0 = z0 := by
    rw [hτdef, Equiv.trans_apply, Equiv.swap_apply_left,
      Equiv.swap_apply_of_ne_of_ne hj1 hz01]
  have hτ1 : τ i1 = z1 := by
    rw [hτdef, Equiv.trans_apply, ← hj1def, Equiv.swap_apply_left]
  have hτv : ∀ i, i ≠ i0 → i ≠ i1 → 2 ≤ (τ i : ℕ) := fun i hi0 hi1 => by
    have h0 : τ i ≠ z0 := hτ0 ▸ τ.injective.ne hi0
    have h1 : τ i ≠ z1 := hτ1 ▸ τ.injective.ne hi1
    have h0' : (τ i : ℕ) ≠ 0 := fun h => h0 (Fin.ext (h.trans hz0.symm))
    have h1' : (τ i : ℕ) ≠ 1 := fun h => h1 (Fin.ext (h.trans hz1.symm))
    omega
  set r : Fin n → Fin (n + 1) := fun i => (τ i).succ with hrdef
  have hrv : ∀ i, i ≠ i0 → i ≠ i1 → 3 ≤ (r i : ℕ) := fun i hi0 hi1 => by
    have h := hτv i hi0 hi1
    have hs : (r i : ℕ) = (τ i : ℕ) + 1 := Fin.val_succ _
    omega
  have hrinj : ∀ i k, r i = r k → i = k := fun i k h =>
    τ.injective (Fin.succ_injective _ h)
  have hv1 : ((1 : Fin (n + 1)) : ℕ) = 1 := val_one_of_one_le (by omega)
  have hv2 : ((1 + 1 : Fin (n + 1)) : ℕ) = 2 := by
    rw [Fin.val_add, hv1, Nat.mod_eq_of_lt (by omega)]
  have hne : ∀ i, i ≠ i0 → i ≠ i1 → ∀ c d : Fin (n + 1), (d : ℕ) ≤ 2 → c + r i ≠ c + d :=
    fun i hi0 hi1 c d hd h => by
      have h' := congrArg Fin.val (add_left_cancel h)
      have := hrv i hi0 hi1
      omega
  have hne0 : ∀ i, i ≠ i0 → i ≠ i1 → ∀ c, c + r i ≠ c := fun i hi0 hi1 c h =>
    hne i hi0 hi1 c 0 (by simp) (h.trans (add_zero c).symm)
  have hne1 : ∀ i, i ≠ i0 → i ≠ i1 → ∀ c, c + r i ≠ c + 1 := fun i hi0 hi1 c =>
    hne i hi0 hi1 c 1 (by omega)
  have hne2 : ∀ i, i ≠ i0 → i ≠ i1 → ∀ c, c + r i ≠ c + 1 + 1 := fun i hi0 hi1 c h =>
    hne i hi0 hi1 c (1 + 1) (by omega) (h.trans (add_assoc c 1 1))
  have hneij : ∀ i k c, i ≠ k → c + r i ≠ c + r k := fun i k c hik h =>
    hik (hrinj i k (add_left_cancel h))
  set σ0 : Fin n → Equiv.Perm (Fin (n + 1)) := fun i =>
    if i = i1 then f' else (Equiv.addRight (r i)).trans (π i) with hσdef
  have hσ1 : σ0 i1 = f' := by simp only [hσdef, if_pos rfl]
  have hval : ∀ i c, i ≠ i0 → i ≠ i1 → A i (σ0 i c) = Pi.single (c + r i) 1 :=
    fun i c hi0 hi1 => by
      simp only [hσdef, if_neg hi1, Equiv.trans_apply, Equiv.coe_addRight]
      exact hA i hi0 hi1 _
  refine exists_columnNormal_of_chain A i0 σ0 (bidiag x) (bidiag_det_ne_zero x s1 hx)
    (fun c i hi => ?_) (fun c => ?_) hA0
  · by_cases hi1 : i = i1
    · rw [hi1, hσ1, bidiag_mulVec, bidiag_mulVec, hw0, hw1, hw2, mul_one, mul_comm]
      exact ⟨CharTwo.add_self_eq_zero _, CharTwo.add_self_eq_zero _⟩
    · rw [hval i c hi hi1, bidiag_mulVec, bidiag_mulVec,
        Pi.single_eq_of_ne (Ne.symm (hne0 i hi hi1 c)),
        Pi.single_eq_of_ne (Ne.symm (hne1 i hi hi1 c)),
        Pi.single_eq_of_ne (Ne.symm (hne2 i hi hi1 c)), mul_zero, add_zero]
      exact ⟨rfl, rfl⟩
  · rw [Fintype.linearIndependent_iff]
    intro l hl
    have hev : ∀ t, ∑ j : {i // i ≠ i0}, l j * A j.1 (σ0 j.1 c) t = 0 := fun t => by
      have h := congrFun hl t
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using h
    have hl1 : l ⟨i1, h10⟩ = 0 := by
      have h := hev c
      rw [Finset.sum_eq_single ⟨i1, h10⟩ (fun j _ hj => by
          have hj1' : j.1 ≠ i1 := fun h => hj (Subtype.ext h)
          rw [hval j.1 c j.2 hj1', Pi.single_eq_of_ne (Ne.symm (hne0 j.1 j.2 hj1' c)),
            mul_zero])
        (fun h => absurd (Finset.mem_univ _) h)] at h
      dsimp only at h
      rw [hσ1, hw0, mul_one] at h
      exact h
    intro j
    by_cases hj : j = ⟨i1, h10⟩
    · rw [hj]
      exact hl1
    · have hj1' : j.1 ≠ i1 := fun h => hj (Subtype.ext h)
      have h := hev (c + r j.1)
      rw [Finset.sum_eq_single j (fun j' _ hj' => by
          by_cases hj'1 : j' = ⟨i1, h10⟩
          · rw [hj'1, hl1, zero_mul]
          · have hj'1' : j'.1 ≠ i1 := fun h => hj'1 (Subtype.ext h)
            rw [hval j'.1 c j'.2 hj'1',
              Pi.single_eq_of_ne (hneij j.1 j'.1 c fun h => hj' (Subtype.ext h.symm)),
              mul_zero])
        (fun h => absurd (Finset.mem_univ j) h), hval j.1 c j.2 hj1', Pi.single_eq_same,
        mul_one] at h
      exact h

/-- **Two free rows.** If every row `i ∉ {i0, i1}` of `A` is the basis `b` in the order `π i`,
row `i0` is any basis and row `i1`, in the coordinates of `b` and the order `f'`, has the window
shape `1, x c, x c * x (c + 1)` on `c, c + 1, c + 2` with one `x s1 = 0`, some placement has
independent column normals. -/
theorem exists_columnNormal_of_rows_eq_but_two_band {n : ℕ}
    (A : Fin n → Fin (n + 1) → Fin (n + 1) → ZMod 2) (i0 i1 : Fin n) (h10 : i1 ≠ i0)
    (b : Fin (n + 1) → Fin (n + 1) → ZMod 2) (hb : LinearIndependent (ZMod 2) b)
    (π : Fin n → Equiv.Perm (Fin (n + 1)))
    (hA : ∀ i, i ≠ i0 → i ≠ i1 → ∀ k, A i (π i k) = b k)
    (hA0 : LinearIndependent (ZMod 2) (A i0))
    (f' : Equiv.Perm (Fin (n + 1))) (x : Fin (n + 1) → ZMod 2) (s1 : Fin (n + 1))
    (hx : x s1 = 0) (hw0 : ∀ c, ((colMat b)⁻¹ *ᵥ A i1 (f' c)) c = 1)
    (hw1 : ∀ c, ((colMat b)⁻¹ *ᵥ A i1 (f' c)) (c + 1) = x c)
    (hw2 : ∀ c, ((colMat b)⁻¹ *ᵥ A i1 (f' c)) (c + 1 + 1) = x c * x (c + 1)) :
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
  obtain ⟨σ, hσ⟩ := exists_columnNormal_of_single_but_two_band
    (fun i k => (colMat b)⁻¹ *ᵥ A i k) i0 i1 h10 π (fun i hi0 hi1 k => by
      show (colMat b)⁻¹ *ᵥ A i (π i k) = Pi.single k 1
      rw [hA i hi0 hi1 k, hcoord]) h0 f' x s1 hx hw0 hw1 hw2
  exact ⟨σ, linearIndependent_columnNormal_of_mulVec A σ (colMat b)⁻¹ hP hσ⟩

/-- **Two free rows, zero band.** If every row `i ∉ {i0, i1}` of `A` is the coordinate basis in the
order `π i`, row `i0` is any basis and row `i1` in the order `f'` has unit diagonal and zero
first and second cyclic subdiagonals, some placement has independent column normals. -/
theorem exists_columnNormal_of_single_but_two_zero_band {n : ℕ}
    (A : Fin n → Fin (n + 1) → Fin (n + 1) → ZMod 2) (i0 i1 : Fin n) (h10 : i1 ≠ i0)
    (π : Fin n → Equiv.Perm (Fin (n + 1)))
    (hA : ∀ i, i ≠ i0 → i ≠ i1 → ∀ k, A i (π i k) = Pi.single k 1)
    (hA0 : LinearIndependent (ZMod 2) (A i0)) (f' : Equiv.Perm (Fin (n + 1)))
    (hw0 : ∀ c, A i1 (f' c) c = 1) (hw1 : ∀ c, A i1 (f' c) (c + 1) = 0)
    (hw2 : ∀ c, A i1 (f' c) (c + 1 + 1) = 0) :
    ∃ σ : Fin n → Equiv.Perm (Fin (n + 1)), LinearIndependent (ZMod 2) (columnNormal A σ) :=
  exists_columnNormal_of_single_but_two_band A i0 i1 h10 π hA hA0 f' 0 0 rfl hw0 hw1
    fun c => by rw [hw2, Pi.zero_apply, zero_mul]

end RotaBinary
