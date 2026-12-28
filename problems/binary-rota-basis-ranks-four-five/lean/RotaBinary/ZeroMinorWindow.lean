import RotaBinary.PairWindow

/-!
# Pair windows of a frame with a zero minor

Two rows of a frame equal to one basis `X` and two rows equal to one basis `Y` (in any positions
and orders) give a pair window at the fifth row as soon as two vectors of `Y` lie in the span of
four vectors of `X`, or two vectors of `X` in the span of four vectors of `Y`
(`pairWindow_of_zeroMinor_rows`, `pairWindow_of_zeroMinor_rows'`).

In the coordinates of `X` the matrix `M` of `Y` has a zero `2 × 2` minor on the rows `R₁` and the
columns `C₃`. Two Laplace partitions (`exists_perm_zeroMinor_blocks`), along `R₁` and then along
`C₃` inside the complement, give row pairs `R₁, R₂, R₃` and column pairs `C₁, C₂, C₃` with the
minors `M₁₂, M₂₃, M₃₁` invertible. The window `k` is spanned by `x_{R_k}` and `y_{C_k}`, and its
forms are the rows of `pairForms A B`, with `A = -M₂₁ adj M₃₁` and `B = -M₃₂ adj M₁₂`:
`(0, I, A)`, `(B, 0, I)`, `(I, 0, 0)` in the blocks of the rows (`pairForms_zeroMinor_ker`); the
inverse is explicit (`pairFormsInv_mul`). Rows `0, 1` are placed by `ρ` and `ρ ∘ pairPartner`,
rows `2, 3` by `κ` and `κ ∘ pairPartner` (`pairWindow_of_pairData`).

The frame `(e, e, J - I, uJ_0, uJ_0)` of the remainder after the chain law receives its pair
window from this law (`allOnesFrame_pairWindow_of_zeroMinor`).

## decide sites

The inequalities of fixed indices `(2 : Fin 6) ≠ 3`, `(0 : Fin 6) ≠ 1`, `(4 : Fin 6) ≠ 5`,
`(0 : Fin 2) ≠ 1` and of the fixed indices of the windows in
`linearIndependent_zeroMinor_window`; the fixed value `(2 : ZMod 2) = 0`; the injectivity of the
fixed map `![2, 3, 0, 1] : Fin 4 → Fin 4`; the values of the fixed permutation
`swap 2 3 * swap 3 4` of `Fin 5`.
-/

set_option autoImplicit false

namespace RotaBinary

open Matrix Finset

/-- Two distinct points go to two distinct points under a product of two transpositions that fixes
every point outside the four. -/
theorem exists_perm_two_points {α : Type} {a b x y : α} (hab : a ≠ b)
    (hxy : x ≠ y) : ∃ σ : Equiv.Perm α, σ a = x ∧ σ b = y ∧
      ∀ z, z ≠ a → z ≠ b → z ≠ x → z ≠ y → σ z = z := by
  classical
  obtain ⟨y', hy'⟩ : ∃ y', y' = Equiv.swap a x y := ⟨_, rfl⟩
  have hay' : a ≠ y' := by
    intro h
    apply hxy
    have h2 : Equiv.swap a x a = Equiv.swap a x y' := by rw [h]
    rwa [Equiv.swap_apply_left, hy', Equiv.swap_apply_self] at h2
  refine ⟨Equiv.swap a x * Equiv.swap b y', ?_, ?_, fun z hza hzb hzx hzy => ?_⟩
  · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hab hay', Equiv.swap_apply_left]
  · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left, hy', Equiv.swap_apply_self]
  · have hzy' : z ≠ y' := by
      intro h
      apply hzy
      have h2 : Equiv.swap a x z = Equiv.swap a x y' := by rw [h]
      rwa [Equiv.swap_apply_of_ne_of_ne hza hzx, hy', Equiv.swap_apply_self] at h2
    rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hzb hzy',
      Equiv.swap_apply_of_ne_of_ne hza hzx]

/-- The coordinates in three blocks of two in the order `{2, 3}`, `{0, 1}`, `{4, 5}`. -/
def pairBlocksMid : Fin 2 ⊕ (Fin 2 ⊕ Fin 2) ≃ Fin 6 where
  toFun
    | Sum.inl a => (![2, 3] : Fin 2 → Fin 6) a
    | Sum.inr (Sum.inl a) => (![0, 1] : Fin 2 → Fin 6) a
    | Sum.inr (Sum.inr a) => (![4, 5] : Fin 2 → Fin 6) a
  invFun c := (![Sum.inr (Sum.inl 0), Sum.inr (Sum.inl 1), Sum.inl 0, Sum.inl 1,
    Sum.inr (Sum.inr 0), Sum.inr (Sum.inr 1)] : Fin 6 → Fin 2 ⊕ (Fin 2 ⊕ Fin 2)) c
  left_inv x := by
    rcases x with a | a | a <;> fin_cases a <;> rfl
  right_inv c := by
    fin_cases c <;> rfl

/-- **Two Laplace partitions around a zero block.** If an invertible `M` over `𝔽₂` vanishes on the
rows `0, 1` and the columns `4, 5`, a reordering `ρ` of the rows fixing `0, 1` and a reordering
`κ` of the columns fixing `4, 5` make the three minors on the rows `{0, 1}, {2, 3}, {4, 5}` and
the columns `{2, 3}, {4, 5}, {0, 1}` equal to one. -/
theorem exists_perm_zeroMinor_blocks (M : Matrix (Fin 6) (Fin 6) (ZMod 2)) (hM : M.det ≠ 0)
    (h04 : M 0 4 = 0) (h05 : M 0 5 = 0) (h14 : M 1 4 = 0) (h15 : M 1 5 = 0) :
    ∃ ρ κ : Equiv.Perm (Fin 6), ρ 0 = 0 ∧ ρ 1 = 1 ∧ κ 4 = 4 ∧ κ 5 = 5 ∧
      M (ρ 0) (κ 2) * M (ρ 1) (κ 3) + M (ρ 0) (κ 3) * M (ρ 1) (κ 2) = 1 ∧
      M (ρ 2) (κ 4) * M (ρ 3) (κ 5) + M (ρ 2) (κ 5) * M (ρ 3) (κ 4) = 1 ∧
      M (ρ 4) (κ 0) * M (ρ 5) (κ 1) + M (ρ 4) (κ 1) * M (ρ 5) (κ 0) = 1 := by
  classical
  have hz : ∀ a b : Fin 2, M ((![0, 1] : Fin 2 → Fin 6) a) ((![4, 5] : Fin 2 → Fin 6) b) = 0 := by
    intro a b
    fin_cases a <;> fin_cases b
    · exact h04
    · exact h05
    · exact h14
    · exact h15
  have hL : (M.submatrix pairBlocks pairBlocks).det ≠ 0 := by
    rw [Matrix.det_submatrix_equiv_self]
    exact hM
  obtain ⟨τ, hτ1, hτ2⟩ := exists_laplace_partition _ hL
  have hav : ∀ a' s, τ (Sum.inl a') ≠ Sum.inr (Sum.inr s) := by
    intro a' s h
    apply hτ1
    refine Matrix.det_eq_zero_of_column_eq_zero a' fun a => ?_
    simp only [Matrix.of_apply, Matrix.submatrix_apply, h]
    exact hz a s
  have hne4 : ∀ a, pairBlocks (τ (Sum.inl a)) ≠ 4 := fun a h =>
    hav a 0 (pairBlocks.injective (h.trans (by rfl)))
  have hne5 : ∀ a, pairBlocks (τ (Sum.inl a)) ≠ 5 := fun a h =>
    hav a 1 (pairBlocks.injective (h.trans (by rfl)))
  have hne01 : pairBlocks (τ (Sum.inl 0)) ≠ pairBlocks (τ (Sum.inl 1)) := fun h =>
    absurd (Sum.inl.inj (τ.injective (pairBlocks.injective h))) (by decide)
  obtain ⟨κ, hκ2, hκ3, hκfix⟩ :=
    exists_perm_two_points (a := (2 : Fin 6)) (b := 3) (by decide) hne01
  have hκ4 : κ 4 = 4 :=
    hκfix 4 (by decide) (by decide) (fun h => hne4 0 h.symm) (fun h => hne4 1 h.symm)
  have hκ5 : κ 5 = 5 :=
    hκfix 5 (by decide) (by decide) (fun h => hne5 0 h.symm) (fun h => hne5 1 h.symm)
  have hθ : Set.MapsTo (τ⁻¹ * (pairBlocksMid.trans (κ.trans pairBlocks.symm)))
      (Set.range Sum.inl) (Set.range Sum.inl) := by
    rintro _ ⟨a, rfl⟩
    refine ⟨a, ?_⟩
    have hκa : κ (pairBlocksMid (Sum.inl a)) = pairBlocks (τ (Sum.inl a)) := by
      fin_cases a
      · exact hκ2
      · exact hκ3
    simp only [Equiv.Perm.mul_apply, Equiv.trans_apply, hκa, Equiv.symm_apply_apply]
    rw [Equiv.Perm.inv_def, Equiv.symm_apply_apply]
  obtain ⟨pq, hpq⟩ := Equiv.Perm.mem_sumCongrHom_range_of_perm_mapsTo_inl hθ
  have h3 : Equiv.Perm.sumCongr pq.1 pq.2 =
      τ⁻¹ * (pairBlocksMid.trans (κ.trans pairBlocks.symm)) := by
    simpa using hpq
  have hq : ∀ b', κ (pairBlocksMid (Sum.inr b')) = pairBlocks (τ (Sum.inr (pq.2 b'))) := by
    intro b'
    have h1 : (τ⁻¹ * (pairBlocksMid.trans (κ.trans pairBlocks.symm))) (Sum.inr b') =
        Sum.inr (pq.2 b') := by
      rw [← h3]
      rfl
    have h2 := congrArg (fun x => pairBlocks (τ x)) h1
    simpa [Equiv.Perm.mul_apply] using h2
  have hB4 : (Matrix.of fun b b' : Fin 2 ⊕ Fin 2 =>
      M (pairBlocks (Sum.inr b)) (κ (pairBlocksMid (Sum.inr b')))).det ≠ 0 := by
    have e : (Matrix.of fun b b' : Fin 2 ⊕ Fin 2 =>
        M (pairBlocks (Sum.inr b)) (κ (pairBlocksMid (Sum.inr b')))) =
        (Matrix.of fun b b' : Fin 2 ⊕ Fin 2 =>
          (M.submatrix pairBlocks pairBlocks) (Sum.inr b) (τ (Sum.inr b'))).submatrix id pq.2 := by
      ext b b'
      simp only [Matrix.of_apply, Matrix.submatrix_apply, id, hq]
    rw [e, Matrix.det_permute']
    refine mul_ne_zero ?_ hτ2
    rcases Int.units_eq_one_or (Equiv.Perm.sign pq.2) with h | h <;> simp [h]
  have hB4T : (Matrix.of fun x y : Fin 2 ⊕ Fin 2 =>
      M (pairBlocks (Sum.inr y)) (κ (pairBlocksMid (Sum.inr (Equiv.sumComm _ _ x))))).det ≠ 0 := by
    have e : (Matrix.of fun x y : Fin 2 ⊕ Fin 2 =>
        M (pairBlocks (Sum.inr y)) (κ (pairBlocksMid (Sum.inr (Equiv.sumComm _ _ x))))) =
        ((Matrix.of fun b b' : Fin 2 ⊕ Fin 2 =>
          M (pairBlocks (Sum.inr b)) (κ (pairBlocksMid (Sum.inr b'))))ᵀ).submatrix
            (Equiv.sumComm (Fin 2) (Fin 2)) id := by
      ext x y
      simp only [Matrix.of_apply, Matrix.submatrix_apply, Matrix.transpose_apply, id]
    rw [e, Matrix.det_permute, Matrix.det_transpose]
    refine mul_ne_zero ?_ hB4
    rcases Int.units_eq_one_or (Equiv.Perm.sign (Equiv.sumComm (Fin 2) (Fin 2))) with h | h <;>
      simp [h]
  obtain ⟨τ2, g1, g2⟩ := exists_laplace_partition _ hB4T
  refine ⟨pairBlocks.symm.trans ((Equiv.sumCongr (Equiv.refl (Fin 2)) τ2).trans pairBlocks), κ,
    rfl, rfl, hκ4, hκ5, ?_, ?_, ?_⟩
  · rw [hκ2, hκ3]
    exact minor_two_eq_one_of_det_ne_zero _ hτ1
  · have e1 : M (pairBlocks (Sum.inr (τ2 (Sum.inl 0)))) (κ 4) *
          M (pairBlocks (Sum.inr (τ2 (Sum.inl 1)))) (κ 5) +
        M (pairBlocks (Sum.inr (τ2 (Sum.inl 1)))) (κ 4) *
          M (pairBlocks (Sum.inr (τ2 (Sum.inl 0)))) (κ 5) = 1 :=
      minor_two_eq_one_of_det_ne_zero _ g1
    change M (pairBlocks (Sum.inr (τ2 (Sum.inl 0)))) (κ 4) *
          M (pairBlocks (Sum.inr (τ2 (Sum.inl 1)))) (κ 5) +
        M (pairBlocks (Sum.inr (τ2 (Sum.inl 0)))) (κ 5) *
          M (pairBlocks (Sum.inr (τ2 (Sum.inl 1)))) (κ 4) = 1
    linear_combination e1
  · have e2 : M (pairBlocks (Sum.inr (τ2 (Sum.inr 0)))) (κ 0) *
          M (pairBlocks (Sum.inr (τ2 (Sum.inr 1)))) (κ 1) +
        M (pairBlocks (Sum.inr (τ2 (Sum.inr 1)))) (κ 0) *
          M (pairBlocks (Sum.inr (τ2 (Sum.inr 0)))) (κ 1) = 1 :=
      minor_two_eq_one_of_det_ne_zero _ g2
    change M (pairBlocks (Sum.inr (τ2 (Sum.inr 0)))) (κ 0) *
          M (pairBlocks (Sum.inr (τ2 (Sum.inr 1)))) (κ 1) +
        M (pairBlocks (Sum.inr (τ2 (Sum.inr 0)))) (κ 1) *
          M (pairBlocks (Sum.inr (τ2 (Sum.inr 1)))) (κ 0) = 1
    linear_combination e2

/-- The sign of a permutation is a unit of `𝔽₂`. -/
theorem sign_cast_ne_zero {n : Type} [Fintype n] [DecidableEq n] (σ : Equiv.Perm n) :
    ((Equiv.Perm.sign σ : ℤ) : ZMod 2) ≠ 0 := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]

/-- The coordinates of a vector recombine the coordinate basis into the vector. -/
theorem sum_smul_single (w : Fin 6 → ZMod 2) :
    ∑ k, w k • (Pi.single k 1 : Fin 6 → ZMod 2) = w := by
  ext r
  simp [Finset.sum_apply, Pi.single_apply]

/-- The partner map as a permutation of the coordinates. -/
def pairPartnerPerm : Equiv.Perm (Fin 6) :=
  Function.Involutive.toPerm pairPartner pairPartner_pairPartner

/-- A pair window of the frame with renumbered rows `A ∘ τ` at `i0` is a pair window of `A` at
`τ i0`. -/
theorem pairWindow_of_perm_rows (A : Fin 5 → Fin 6 → Fin 6 → ZMod 2)
    (τ : Equiv.Perm (Fin 5)) (i0 : Fin 5) (h : PairWindow (fun i => A (τ i)) i0) :
    PairWindow A (τ i0) := by
  obtain ⟨Φ, σ0, hΦ, hker, hind⟩ := h
  refine ⟨Φ, fun j => σ0 (τ.symm j), hΦ, fun c j hj => ?_, fun c => ?_⟩
  · have hi : τ.symm j ≠ i0 := fun e => hj (τ.symm_apply_eq.1 e)
    simpa only [Equiv.apply_symm_apply] using hker c (τ.symm j) hi
  · have hf : Function.Injective fun j : {j : Fin 5 // j ≠ τ i0} =>
        (⟨τ.symm j.1, fun e => j.2 (τ.symm_apply_eq.1 e)⟩ : {i // i ≠ i0}) :=
      fun a b e => Subtype.ext (τ.symm.injective (congrArg Subtype.val e))
    have hc := (hind c).comp _ hf
    convert hc using 1
    funext j
    simp only [Function.comp_apply, Equiv.apply_symm_apply]

/-- **Pair window from pair data.** Rows `0, 1` hold the basis `X` and rows `2, 3` the basis `Y` in
any orders `π`. If the forms `c, pairPartner c` of an invertible `Φ` vanish on `X (ρ c)` and on
`Y (κ c)`, and the four vectors of every window are independent, the frame has a pair window at
the row `4`. -/
theorem pairWindow_of_pairData (A : Fin 5 → Fin 6 → Fin 6 → ZMod 2)
    (X Y : Fin 6 → Fin 6 → ZMod 2) (π : Fin 5 → Equiv.Perm (Fin 6))
    (hA : ∀ k, A 0 (π 0 k) = X k ∧ A 1 (π 1 k) = X k ∧ A 2 (π 2 k) = Y k ∧ A 3 (π 3 k) = Y k)
    (Φ : Matrix (Fin 6) (Fin 6) (ZMod 2)) (hΦ : Φ.det ≠ 0) (ρ κ : Equiv.Perm (Fin 6))
    (hX : ∀ c, (Φ *ᵥ X (ρ c)) c = 0 ∧ (Φ *ᵥ X (ρ c)) (pairPartner c) = 0)
    (hY : ∀ c, (Φ *ᵥ Y (κ c)) c = 0 ∧ (Φ *ᵥ Y (κ c)) (pairPartner c) = 0)
    (hli : ∀ c, LinearIndependent (ZMod 2)
      ![X (ρ c), X (ρ (pairPartner c)), Y (κ c), Y (κ (pairPartner c))]) :
    PairWindow A 4 := by
  refine ⟨Φ, ![ρ.trans (π 0), (pairPartnerPerm.trans ρ).trans (π 1), κ.trans (π 2),
    (pairPartnerPerm.trans κ).trans (π 3), 1], hΦ, fun c i hi => ?_, fun c => ?_⟩
  · fin_cases i
    · change (Φ *ᵥ A 0 (π 0 (ρ c))) c = 0 ∧ (Φ *ᵥ A 0 (π 0 (ρ c))) (pairPartner c) = 0
      rw [(hA (ρ c)).1]
      exact hX c
    · change (Φ *ᵥ A 1 (π 1 (ρ (pairPartner c)))) c = 0 ∧
        (Φ *ᵥ A 1 (π 1 (ρ (pairPartner c)))) (pairPartner c) = 0
      rw [(hA (ρ (pairPartner c))).2.1]
      have h := hX (pairPartner c)
      rw [pairPartner_pairPartner] at h
      exact ⟨h.2, h.1⟩
    · change (Φ *ᵥ A 2 (π 2 (κ c))) c = 0 ∧ (Φ *ᵥ A 2 (π 2 (κ c))) (pairPartner c) = 0
      rw [(hA (κ c)).2.2.1]
      exact hY c
    · change (Φ *ᵥ A 3 (π 3 (κ (pairPartner c)))) c = 0 ∧
        (Φ *ᵥ A 3 (π 3 (κ (pairPartner c)))) (pairPartner c) = 0
      rw [(hA (κ (pairPartner c))).2.2.2]
      have h := hY (pairPartner c)
      rw [pairPartner_pairPartner] at h
      exact ⟨h.2, h.1⟩
    · exact absurd rfl hi
  · refine (linearIndependent_equiv (finSuccAboveEquiv (4 : Fin 5))).1 ?_
    convert hli c using 1
    funext k
    fin_cases k
    · exact (hA (ρ c)).1
    · exact (hA (ρ (pairPartner c))).2.1
    · exact (hA (κ c)).2.2.1
    · exact (hA (κ (pairPartner c))).2.2.2

/-- Two coordinate vectors and two vectors with a nonzero minor on two other coordinates are
independent. -/
theorem linearIndependent_single_single_of_minor {c c' r r' : Fin 6} (hcc' : c ≠ c')
    (hrc : r ≠ c) (hrc' : r ≠ c') (hr'c : r' ≠ c) (hr'c' : r' ≠ c')
    (u v : Fin 6 → ZMod 2) (h : u r * v r' - u r' * v r ≠ 0) :
    LinearIndependent (ZMod 2) ![Pi.single c 1, Pi.single c' 1, u, v] := by
  rw [Fintype.linearIndependent_iff]
  intro l hl
  have er : l 2 * u r + l 3 * v r = 0 := by
    simpa [Fin.sum_univ_four, Pi.single_apply, hrc, hrc'] using congrFun hl r
  have er' : l 2 * u r' + l 3 * v r' = 0 := by
    simpa [Fin.sum_univ_four, Pi.single_apply, hr'c, hr'c'] using congrFun hl r'
  have hl2 : l 2 = 0 := by
    have e : l 2 * (u r * v r' - u r' * v r) = 0 := by
      linear_combination v r' * er - v r * er'
    exact (mul_eq_zero.1 e).resolve_right h
  have hl3 : l 3 = 0 := by
    have e : l 3 * (u r * v r' - u r' * v r) = 0 := by
      linear_combination u r * er' - u r' * er
    exact (mul_eq_zero.1 e).resolve_right h
  have ec : l 0 + l 2 * u c + l 3 * v c = 0 := by
    simpa [Fin.sum_univ_four, Pi.single_apply, hcc'] using congrFun hl c
  have ec' : l 1 + l 2 * u c' + l 3 * v c' = 0 := by
    simpa [Fin.sum_univ_four, Pi.single_apply, hcc'.symm] using congrFun hl c'
  have hl0 : l 0 = 0 := by linear_combination ec - u c * hl2 - v c * hl3
  have hl1 : l 1 = 0 := by linear_combination ec' - u c' * hl2 - v c' * hl3
  intro k
  fin_cases k
  exacts [hl0, hl1, hl2, hl3]

/-- The forms of three pair windows from two `2 × 2` blocks `a`, `b`: in the blocks
`{0, 1}, {2, 3}, {4, 5}` the rows are `(0, I, a)`, `(b, 0, I)`, `(I, 0, 0)`. -/
def pairForms (a b : Matrix (Fin 2) (Fin 2) (ZMod 2)) : Matrix (Fin 6) (Fin 6) (ZMod 2) :=
  !![0, 0, 1, 0, a 0 0, a 0 1;
    0, 0, 0, 1, a 1 0, a 1 1;
    b 0 0, b 0 1, 0, 0, 1, 0;
    b 1 0, b 1 1, 0, 0, 0, 1;
    1, 0, 0, 0, 0, 0;
    0, 1, 0, 0, 0, 0]

/-- The inverse of `pairForms a b`: `(0, 0, I)`, `(I, -a, a b)`, `(0, I, -b)`. -/
def pairFormsInv (a b : Matrix (Fin 2) (Fin 2) (ZMod 2)) : Matrix (Fin 6) (Fin 6) (ZMod 2) :=
  !![0, 0, 0, 0, 1, 0;
    0, 0, 0, 0, 0, 1;
    1, 0, -a 0 0, -a 0 1, a 0 0 * b 0 0 + a 0 1 * b 1 0, a 0 0 * b 0 1 + a 0 1 * b 1 1;
    0, 1, -a 1 0, -a 1 1, a 1 0 * b 0 0 + a 1 1 * b 1 0, a 1 0 * b 0 1 + a 1 1 * b 1 1;
    0, 0, 1, 0, -b 0 0, -b 0 1;
    0, 0, 0, 1, -b 1 0, -b 1 1]

theorem pairFormsInv_mul (a b : Matrix (Fin 2) (Fin 2) (ZMod 2)) :
    pairFormsInv a b * pairForms a b = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pairFormsInv, pairForms, Matrix.mul_apply, Fin.sum_univ_succ,
      -ZMod.neg_eq_self_mod_two]

theorem pairForms_det_ne_zero (a b : Matrix (Fin 2) (Fin 2) (ZMod 2)) :
    (pairForms a b).det ≠ 0 := by
  have h := congrArg Matrix.det (pairFormsInv_mul a b)
  rw [Matrix.det_mul, Matrix.det_one] at h
  exact right_ne_zero_of_mul_eq_one h

theorem pairForms_mulVec (a b : Matrix (Fin 2) (Fin 2) (ZMod 2)) (v : Fin 6 → ZMod 2) :
    pairForms a b *ᵥ v = ![v 2 + a 0 0 * v 4 + a 0 1 * v 5, v 3 + a 1 0 * v 4 + a 1 1 * v 5,
      b 0 0 * v 0 + b 0 1 * v 1 + v 4, b 1 0 * v 0 + b 1 1 * v 1 + v 5, v 0, v 1] := by
  ext r
  fin_cases r <;> simp [pairForms, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] <;> ring

/-- The forms of a window vanish on the two coordinate vectors of the window. -/
theorem pairForms_single_ker (a b : Matrix (Fin 2) (Fin 2) (ZMod 2)) (c : Fin 6) :
    (pairForms a b *ᵥ Pi.single c 1) c = 0 ∧
      (pairForms a b *ᵥ Pi.single c 1) (pairPartner c) = 0 := by
  rw [pairForms_mulVec]
  fin_cases c <;> simp [pairPartner]

/-- The block `-M₂₁ adj M₃₁` (rows `{2, 3}` and `{4, 5}`, columns `{0, 1}`). -/
def zeroMinorBlockA (N : Matrix (Fin 6) (Fin 6) (ZMod 2)) : Matrix (Fin 2) (Fin 2) (ZMod 2) :=
  !![-(N 2 0 * N 5 1) + N 2 1 * N 5 0, N 2 0 * N 4 1 - N 2 1 * N 4 0;
    -(N 3 0 * N 5 1) + N 3 1 * N 5 0, N 3 0 * N 4 1 - N 3 1 * N 4 0]

/-- The block `-M₃₂ adj M₁₂` (rows `{4, 5}` and `{0, 1}`, columns `{2, 3}`). -/
def zeroMinorBlockB (N : Matrix (Fin 6) (Fin 6) (ZMod 2)) : Matrix (Fin 2) (Fin 2) (ZMod 2) :=
  !![-(N 4 2 * N 1 3) + N 4 3 * N 1 2, N 4 2 * N 0 3 - N 4 3 * N 0 2;
    -(N 5 2 * N 1 3) + N 5 3 * N 1 2, N 5 2 * N 0 3 - N 5 3 * N 0 2]

/-- **The forms of the windows vanish on the columns of `N`** when `N` vanishes on the rows
`{0, 1}` and the columns `{4, 5}` and its minors `M₃₁`, `M₁₂` are one. -/
theorem pairForms_zeroMinor_ker (N : Matrix (Fin 6) (Fin 6) (ZMod 2))
    (h31 : N 4 0 * N 5 1 - N 4 1 * N 5 0 = 1) (h12 : N 0 2 * N 1 3 - N 0 3 * N 1 2 = 1)
    (h04 : N 0 4 = 0) (h05 : N 0 5 = 0) (h14 : N 1 4 = 0) (h15 : N 1 5 = 0) (c : Fin 6) :
    (pairForms (zeroMinorBlockA N) (zeroMinorBlockB N) *ᵥ fun r => N r c) c = 0 ∧
      (pairForms (zeroMinorBlockA N) (zeroMinorBlockB N) *ᵥ fun r => N r c)
        (pairPartner c) = 0 := by
  rw [pairForms_mulVec]
  fin_cases c
  · refine ⟨?_, ?_⟩
    · change N 2 0 + (-(N 2 0 * N 5 1) + N 2 1 * N 5 0) * N 4 0 +
        (N 2 0 * N 4 1 - N 2 1 * N 4 0) * N 5 0 = 0
      linear_combination (-N 2 0) * h31
    · change N 3 0 + (-(N 3 0 * N 5 1) + N 3 1 * N 5 0) * N 4 0 +
        (N 3 0 * N 4 1 - N 3 1 * N 4 0) * N 5 0 = 0
      linear_combination (-N 3 0) * h31
  · refine ⟨?_, ?_⟩
    · change N 3 1 + (-(N 3 0 * N 5 1) + N 3 1 * N 5 0) * N 4 1 +
        (N 3 0 * N 4 1 - N 3 1 * N 4 0) * N 5 1 = 0
      linear_combination (-N 3 1) * h31
    · change N 2 1 + (-(N 2 0 * N 5 1) + N 2 1 * N 5 0) * N 4 1 +
        (N 2 0 * N 4 1 - N 2 1 * N 4 0) * N 5 1 = 0
      linear_combination (-N 2 1) * h31
  · refine ⟨?_, ?_⟩
    · change (-(N 4 2 * N 1 3) + N 4 3 * N 1 2) * N 0 2 +
        (N 4 2 * N 0 3 - N 4 3 * N 0 2) * N 1 2 + N 4 2 = 0
      linear_combination (-N 4 2) * h12
    · change (-(N 5 2 * N 1 3) + N 5 3 * N 1 2) * N 0 2 +
        (N 5 2 * N 0 3 - N 5 3 * N 0 2) * N 1 2 + N 5 2 = 0
      linear_combination (-N 5 2) * h12
  · refine ⟨?_, ?_⟩
    · change (-(N 5 2 * N 1 3) + N 5 3 * N 1 2) * N 0 3 +
        (N 5 2 * N 0 3 - N 5 3 * N 0 2) * N 1 3 + N 5 3 = 0
      linear_combination (-N 5 3) * h12
    · change (-(N 4 2 * N 1 3) + N 4 3 * N 1 2) * N 0 3 +
        (N 4 2 * N 0 3 - N 4 3 * N 0 2) * N 1 3 + N 4 3 = 0
      linear_combination (-N 4 3) * h12
  · exact ⟨h04, h14⟩
  · exact ⟨h15, h05⟩

/-- **The four vectors of every window are independent**: the window `{0, 1}` by the minor `M₃₁`,
the window `{2, 3}` by `M₁₂`, the window `{4, 5}` by `M₂₃`. -/
theorem linearIndependent_zeroMinor_window (N : Matrix (Fin 6) (Fin 6) (ZMod 2))
    (h31 : N 4 0 * N 5 1 - N 4 1 * N 5 0 = 1) (h12 : N 0 2 * N 1 3 - N 0 3 * N 1 2 = 1)
    (h23 : N 2 4 * N 3 5 - N 2 5 * N 3 4 = 1) (c : Fin 6) :
    LinearIndependent (ZMod 2) ![Pi.single c 1, Pi.single (pairPartner c) 1,
      fun r => N r c, fun r => N r (pairPartner c)] := by
  fin_cases c
  · exact linearIndependent_single_single_of_minor (r := 4) (r' := 5) (by decide) (by decide)
      (by decide) (by decide) (by decide) _ _ (show N 4 0 * N 5 1 - N 5 0 * N 4 1 ≠ 0 from
        fun h0 => one_ne_zero (by linear_combination -h31 + h0 : (1 : ZMod 2) = 0))
  · exact linearIndependent_single_single_of_minor (r := 4) (r' := 5) (by decide) (by decide)
      (by decide) (by decide) (by decide) _ _ (show N 4 1 * N 5 0 - N 5 1 * N 4 0 ≠ 0 from
        fun h0 => one_ne_zero (by linear_combination -h31 - h0 : (1 : ZMod 2) = 0))
  · exact linearIndependent_single_single_of_minor (r := 0) (r' := 1) (by decide) (by decide)
      (by decide) (by decide) (by decide) _ _ (show N 0 2 * N 1 3 - N 1 2 * N 0 3 ≠ 0 from
        fun h0 => one_ne_zero (by linear_combination -h12 + h0 : (1 : ZMod 2) = 0))
  · exact linearIndependent_single_single_of_minor (r := 0) (r' := 1) (by decide) (by decide)
      (by decide) (by decide) (by decide) _ _ (show N 0 3 * N 1 2 - N 1 3 * N 0 2 ≠ 0 from
        fun h0 => one_ne_zero (by linear_combination -h12 - h0 : (1 : ZMod 2) = 0))
  · exact linearIndependent_single_single_of_minor (r := 2) (r' := 3) (by decide) (by decide)
      (by decide) (by decide) (by decide) _ _ (show N 2 4 * N 3 5 - N 3 4 * N 2 5 ≠ 0 from
        fun h0 => one_ne_zero (by linear_combination -h23 + h0 : (1 : ZMod 2) = 0))
  · exact linearIndependent_single_single_of_minor (r := 2) (r' := 3) (by decide) (by decide)
      (by decide) (by decide) (by decide) _ _ (show N 2 5 * N 3 4 - N 3 5 * N 2 4 ≠ 0 from
        fun h0 => one_ne_zero (by linear_combination -h23 - h0 : (1 : ZMod 2) = 0))


/-- **Pair data from a zero minor.** If two vectors `Y p, Y q` of a basis lie in the span of the
vectors of a basis `X` other than `X i, X j`, there are forms `Φ` and placements `ρ, κ` of `X` and
`Y` with three pair windows: the forms `c, pairPartner c` vanish on `X (ρ c)` and `Y (κ c)`, and
the four vectors of every window are independent. -/
theorem exists_pairData_of_zeroMinor (X Y : Fin 6 → Fin 6 → ZMod 2)
    (hX : LinearIndependent (ZMod 2) X) (hY : LinearIndependent (ZMod 2) Y) {i j p q : Fin 6}
    (hij : i ≠ j) (hpq : p ≠ q) (a b : Fin 6 → ZMod 2) (hai : a i = 0) (haj : a j = 0)
    (hbi : b i = 0) (hbj : b j = 0) (hp : Y p = ∑ k, a k • X k) (hq : Y q = ∑ k, b k • X k) :
    ∃ (Φ : Matrix (Fin 6) (Fin 6) (ZMod 2)) (ρ κ : Equiv.Perm (Fin 6)), Φ.det ≠ 0 ∧
      (∀ c, (Φ *ᵥ X (ρ c)) c = 0 ∧ (Φ *ᵥ X (ρ c)) (pairPartner c) = 0) ∧
      (∀ c, (Φ *ᵥ Y (κ c)) c = 0 ∧ (Φ *ᵥ Y (κ c)) (pairPartner c) = 0) ∧
      ∀ c, LinearIndependent (ZMod 2)
        ![X (ρ c), X (ρ (pairPartner c)), Y (κ c), Y (κ (pairPartner c))] := by
  classical
  have h2 : (2 : ZMod 2) = 0 := by decide
  obtain ⟨Q, hQX⟩ : ∃ Q : Matrix (Fin 6) (Fin 6) (ZMod 2), Q * colMat X = 1 :=
    ⟨_, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 (det_colMat_ne_zero hX))⟩
  have hdQ : Q.det ≠ 0 := by
    have h := congrArg Matrix.det hQX
    rw [Matrix.det_mul, Matrix.det_one] at h
    exact left_ne_zero_of_mul_eq_one h
  have hQe : ∀ k, Q *ᵥ X k = Pi.single k 1 := fun k => by
    rw [← colMat_mulVec_single X k, Matrix.mulVec_mulVec, hQX, Matrix.one_mulVec]
  have hQs : ∀ w : Fin 6 → ZMod 2, Q *ᵥ (∑ k, w k • X k) = w := fun w => by
    rw [Matrix.mulVec_sum]
    simp only [Matrix.mulVec_smul, hQe]
    exact sum_smul_single w
  have hMc : ∀ k r, (Q *ᵥ Y k) r = (Q * colMat Y) r k := fun k r => by
    rw [← colMat_mulVec_single Y k, Matrix.mulVec_mulVec]
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  have hdM : (Q * colMat Y).det ≠ 0 := by
    rw [Matrix.det_mul]
    exact mul_ne_zero hdQ (det_colMat_ne_zero hY)
  have hMp : ∀ r, (Q * colMat Y) r p = a r := fun r => by rw [← hMc, hp, hQs]
  have hMq : ∀ r, (Q * colMat Y) r q = b r := fun r => by rw [← hMc, hq, hQs]
  obtain ⟨ρ0, hρ0, hρ1, -⟩ := exists_perm_two_points (a := (0 : Fin 6)) (b := 1) (by decide) hij
  obtain ⟨κ0, hκ4, hκ5, -⟩ := exists_perm_two_points (a := (4 : Fin 6)) (b := 5) (by decide) hpq
  have hdM' : ((Q * colMat Y).submatrix ρ0 κ0).det ≠ 0 := by
    have e : (Q * colMat Y).submatrix ρ0 κ0 =
        ((Q * colMat Y).submatrix ρ0 id).submatrix id κ0 := rfl
    rw [e, Matrix.det_permute', Matrix.det_permute]
    exact mul_ne_zero (sign_cast_ne_zero _) (mul_ne_zero (sign_cast_ne_zero _) hdM)
  have z04 : (Q * colMat Y).submatrix ρ0 κ0 0 4 = 0 := by
    change (Q * colMat Y) (ρ0 0) (κ0 4) = 0
    rw [hρ0, hκ4, hMp, hai]
  have z05 : (Q * colMat Y).submatrix ρ0 κ0 0 5 = 0 := by
    change (Q * colMat Y) (ρ0 0) (κ0 5) = 0
    rw [hρ0, hκ5, hMq, hbi]
  have z14 : (Q * colMat Y).submatrix ρ0 κ0 1 4 = 0 := by
    change (Q * colMat Y) (ρ0 1) (κ0 4) = 0
    rw [hρ1, hκ4, hMp, haj]
  have z15 : (Q * colMat Y).submatrix ρ0 κ0 1 5 = 0 := by
    change (Q * colMat Y) (ρ0 1) (κ0 5) = 0
    rw [hρ1, hκ5, hMq, hbj]
  obtain ⟨ρ1, κ1, hρ10, hρ11, hκ14, hκ15, m12, m23, m31⟩ :=
    exists_perm_zeroMinor_blocks _ hdM' z04 z05 z14 z15
  set N := (Q * colMat Y).submatrix (ρ1.trans ρ0) (κ1.trans κ0)
  have n04 : N 0 4 = 0 := by
    change (Q * colMat Y).submatrix ρ0 κ0 (ρ1 0) (κ1 4) = 0
    rw [hρ10, hκ14]
    exact z04
  have n05 : N 0 5 = 0 := by
    change (Q * colMat Y).submatrix ρ0 κ0 (ρ1 0) (κ1 5) = 0
    rw [hρ10, hκ15]
    exact z05
  have n14 : N 1 4 = 0 := by
    change (Q * colMat Y).submatrix ρ0 κ0 (ρ1 1) (κ1 4) = 0
    rw [hρ11, hκ14]
    exact z14
  have n15 : N 1 5 = 0 := by
    change (Q * colMat Y).submatrix ρ0 κ0 (ρ1 1) (κ1 5) = 0
    rw [hρ11, hκ15]
    exact z15
  have h12N : N 0 2 * N 1 3 - N 0 3 * N 1 2 = 1 := by
    have e : N 0 2 * N 1 3 + N 0 3 * N 1 2 = 1 := m12
    linear_combination e - N 0 3 * N 1 2 * h2
  have h23N : N 2 4 * N 3 5 - N 2 5 * N 3 4 = 1 := by
    have e : N 2 4 * N 3 5 + N 2 5 * N 3 4 = 1 := m23
    linear_combination e - N 2 5 * N 3 4 * h2
  have h31N : N 4 0 * N 5 1 - N 4 1 * N 5 0 = 1 := by
    have e : N 4 0 * N 5 1 + N 4 1 * N 5 0 = 1 := m31
    linear_combination e - N 4 1 * N 5 0 * h2
  have hP : ∀ w : Fin 6 → ZMod 2,
      ((1 : Matrix (Fin 6) (Fin 6) (ZMod 2)).submatrix (ρ1.trans ρ0) id) *ᵥ w =
        fun r => w ((ρ1.trans ρ0) r) := fun w => by
    ext r
    simp [Matrix.mulVec, dotProduct, Matrix.one_apply]
  have hdP : ((1 : Matrix (Fin 6) (Fin 6) (ZMod 2)).submatrix (ρ1.trans ρ0) id).det ≠ 0 := by
    rw [Matrix.det_permute, Matrix.det_one, mul_one]
    exact sign_cast_ne_zero _
  set P := (1 : Matrix (Fin 6) (Fin 6) (ZMod 2)).submatrix (ρ1.trans ρ0) id
  have hLx : ∀ k, (P * Q) *ᵥ X ((ρ1.trans ρ0) k) = Pi.single k 1 := fun k => by
    rw [← Matrix.mulVec_mulVec, hQe, hP]
    ext r
    simp [Pi.single_apply]
  have hLy : ∀ k, (P * Q) *ᵥ Y ((κ1.trans κ0) k) = fun r => N r k := fun k => by
    rw [← Matrix.mulVec_mulVec, hP]
    ext r
    exact hMc _ _
  refine ⟨pairForms (zeroMinorBlockA N) (zeroMinorBlockB N) * (P * Q), ρ1.trans ρ0,
    κ1.trans κ0, ?_, fun c => ?_, fun c => ?_, fun c => ?_⟩
  · rw [Matrix.det_mul, Matrix.det_mul]
    exact mul_ne_zero (pairForms_det_ne_zero _ _) (mul_ne_zero hdP hdQ)
  · rw [← Matrix.mulVec_mulVec, hLx]
    exact pairForms_single_ker _ _ c
  · rw [← Matrix.mulVec_mulVec, hLy]
    exact pairForms_zeroMinor_ker N h31N h12N n04 n05 n14 n15 c
  · refine LinearIndependent.of_comp (Matrix.mulVecLin (P * Q)) ?_
    convert linearIndependent_zeroMinor_window N h31N h12N h23N c using 1
    funext k
    fin_cases k
    · exact hLx c
    · exact hLx (pairPartner c)
    · exact hLy c
    · exact hLy (pairPartner c)

/-- **Zero-minor pair window law.** Rows `τ 0, τ 1` of a frame hold the basis `X` and rows
`τ 2, τ 3` the basis `Y`, in any orders. If two vectors of `Y` lie in the span of four
vectors of `X`, the frame has a pair window at the row `τ 4`, whatever that row is. -/
theorem pairWindow_of_zeroMinor_rows (A : Fin 5 → Fin 6 → Fin 6 → ZMod 2)
    (τ : Equiv.Perm (Fin 5)) (π : Fin 5 → Equiv.Perm (Fin 6)) (X Y : Fin 6 → Fin 6 → ZMod 2)
    (hX : LinearIndependent (ZMod 2) X) (hY : LinearIndependent (ZMod 2) Y)
    (hA : ∀ k, A (τ 0) (π 0 k) = X k ∧ A (τ 1) (π 1 k) = X k ∧ A (τ 2) (π 2 k) = Y k ∧
      A (τ 3) (π 3 k) = Y k)
    {i j p q : Fin 6} (hij : i ≠ j) (hpq : p ≠ q) (a b : Fin 6 → ZMod 2) (hai : a i = 0)
    (haj : a j = 0) (hbi : b i = 0) (hbj : b j = 0) (hp : Y p = ∑ k, a k • X k)
    (hq : Y q = ∑ k, b k • X k) : PairWindow A (τ 4) := by
  obtain ⟨Φ, ρ, κ, hΦ, h1, h2, h3⟩ :=
    exists_pairData_of_zeroMinor X Y hX hY hij hpq a b hai haj hbi hbj hp hq
  exact pairWindow_of_perm_rows A τ 4
    (pairWindow_of_pairData (fun i => A (τ i)) X Y π hA Φ hΦ ρ κ h1 h2 h3)

/-- **Zero-minor pair window law, the other basis.** The same frame has a pair window at the row
`τ 4` if two vectors of `X` lie in the span of four vectors of `Y`. -/
theorem pairWindow_of_zeroMinor_rows' (A : Fin 5 → Fin 6 → Fin 6 → ZMod 2)
    (τ : Equiv.Perm (Fin 5)) (π : Fin 5 → Equiv.Perm (Fin 6)) (X Y : Fin 6 → Fin 6 → ZMod 2)
    (hX : LinearIndependent (ZMod 2) X) (hY : LinearIndependent (ZMod 2) Y)
    (hA : ∀ k, A (τ 0) (π 0 k) = X k ∧ A (τ 1) (π 1 k) = X k ∧ A (τ 2) (π 2 k) = Y k ∧
      A (τ 3) (π 3 k) = Y k)
    {i j p q : Fin 6} (hij : i ≠ j) (hpq : p ≠ q) (a b : Fin 6 → ZMod 2) (hai : a i = 0)
    (haj : a j = 0) (hbi : b i = 0) (hbj : b j = 0) (hp : X p = ∑ k, a k • Y k)
    (hq : X q = ∑ k, b k • Y k) : PairWindow A (τ 4) := by
  obtain ⟨Φ, ρ, κ, hΦ, h1, h2, h3⟩ :=
    exists_pairData_of_zeroMinor Y X hY hX hij hpq a b hai haj hbi hbj hp hq
  have hσ : Function.Injective (![2, 3, 0, 1] : Fin 4 → Fin 4) := by decide
  refine pairWindow_of_perm_rows A τ 4
    (pairWindow_of_pairData (fun i => A (τ i)) X Y π hA Φ hΦ κ ρ h2 h1 fun c => ?_)
  convert (h3 c).comp _ hσ using 1
  funext k
  fin_cases k <;> rfl

/-- **The frame `(e, e, J - I, uJ_0, uJ_0)` receives its pair window from the law**: the vectors
`e_4, e_5` of `uJ_0` lie in the span of `e_2, …, e_5`. The frame lies in the remainder after the
chain law and has no meeting triple. -/
theorem allOnesFrame_pairWindow_of_zeroMinor :
    ChainRemainderSix (twoWindowFrame complementBasis allOnesRow allOnesRow) ∧
      ¬ MeetingTriple (twoWindowFrame complementBasis allOnesRow allOnesRow) ∧
        PairWindow (twoWindowFrame complementBasis allOnesRow allOnesRow) 2 := by
  refine ⟨chainRemainderSix_allOnesFrame, not_meetingTriple_allOnesFrame, ?_⟩
  obtain ⟨τ, hτ⟩ : ∃ τ : Equiv.Perm (Fin 5), τ = Equiv.swap 2 3 * Equiv.swap 3 4 :=
    ⟨_, rfl⟩
  have hτ0 : τ 0 = 0 := by rw [hτ]; decide
  have hτ1 : τ 1 = 1 := by rw [hτ]; decide
  have hτ2 : τ 2 = 3 := by rw [hτ]; decide
  have hτ3 : τ 3 = 4 := by rw [hτ]; decide
  have hτ4 : τ 4 = 2 := by rw [hτ]; decide
  have hX : LinearIndependent (ZMod 2) fun t : Fin 6 => (Pi.single t 1 : Fin 6 → ZMod 2) := by
    have h := chainRemainderSix_allOnesFrame.1.1 0
    rwa [twoWindowFrame_zero] at h
  have hY : LinearIndependent (ZMod 2) allOnesRow := by
    have h := chainRemainderSix_allOnesFrame.1.1 3
    rwa [twoWindowFrame_three] at h
  rw [← hτ4]
  refine pairWindow_of_zeroMinor_rows _ τ (fun _ => 1) (fun t => Pi.single t 1) allOnesRow hX hY
    (fun k => ?_) (i := 0) (j := 1) (p := 4) (q := 5) (by decide) (by decide)
    (Pi.single 4 1) (Pi.single 5 1) (by simp) (by simp) (by simp) (by simp) ?_ ?_
  · rw [hτ0, hτ1, hτ2, hτ3, twoWindowFrame_zero, twoWindowFrame_one, twoWindowFrame_three,
      twoWindowFrame_four]
    exact ⟨rfl, rfl, rfl, rfl⟩
  · rw [sum_smul_single]
    exact allOnesRow_of_ne (by decide)
  · rw [sum_smul_single]
    exact allOnesRow_of_ne (by decide)

end RotaBinary
