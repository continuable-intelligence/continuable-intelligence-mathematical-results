import DepolarizingThreshold.LiftedSOSLevels

/-!
The second lifting level is closed under composition with a channel on the output, hence it is an
up-set in the noise of `D_p^{⊗m}`.

For a Kraus family `D` on the output of `N` and `L' = Φ_D(L)`,
`S_{D ∘ N}(L) = S_N(L') + Φ_N(KS_D(L)) + Φ_N(KS_D(Lᴴ))` with `KS_D(L) = Φ_D(L Lᴴ) - L' L'ᴴ`
(`schwarzOp_comp_left`). The vectors of the second level at `L'` are images of those at `L`
under `1 ⊗ 1 ⊗ conj C_D` and `1 ⊗ 1 ⊗ C_D` (`coefMat`, `secondVec_adjointMap`,
`secondVecB_adjointMap`), and the two Kadison-Schwarz terms are first-level squares at the inputs
`N_k x` (`liftedOne D - liftedThree D`; at `Lᴴ` through the swap of the two indices of `L`,
`swapMat`) (`schwarzValue_comp_left`). So a second-level certificate of `N` gives one of
`D ∘ N` (`levelTwoSOS_comp_left`). With `D_{p'}^{⊗m} = D_q^{⊗m} ∘ D_p^{⊗m}` the second level is
an up-set in `p` on `[0, 3/4]` (`levelTwoSOS_depolarizing_mono`), and with
`levelTwoSOS_quarter` it holds on `[1/4, 3/4]` for every number of uses
(`levelTwoSOS_of_quarter_le`).
-/

set_option autoImplicit false

open Matrix
open scoped Kronecker ComplexOrder

namespace DepolarizingThreshold

section Substitution

variable {ν β γ : Type*} [Fintype ν] [Fintype γ]

/-- The coefficients of `vec Φ_D(L)` on `vec L`:
`C_D((u, w), (c, d)) = ∑_j conj (D_j c u) D_j d w`. -/
def coefMat (D : ν → Matrix γ β ℂ) : Matrix (β × β) (γ × γ) ℂ :=
  of fun s t => ∑ j, star (D j t.1 s.1) * D j t.2 s.2

theorem vec_adjointMap (D : ν → Matrix γ β ℂ) (L : Matrix γ γ ℂ) :
    (fun s : β × β => adjointMap D L s.1 s.2) = coefMat D *ᵥ fun t => L t.1 t.2 := by
  ext s
  simp only [adjointMap, Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, mulVec,
    dotProduct, coefMat, of_apply, Fintype.sum_prod_type, Finset.sum_mul]
  conv_lhs => enter [2, c]; rw [Finset.sum_comm]
  conv_lhs => rw [Finset.sum_comm]
  conv_lhs => enter [2, i]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro i _
  refine Finset.sum_congr rfl ?_
  intro j _
  refine Finset.sum_congr rfl ?_
  intro c _
  ring

theorem conjVec_adjointMap (D : ν → Matrix γ β ℂ) (L : Matrix γ γ ℂ) :
    (fun s : β × β => star (adjointMap D L s.1 s.2)) =
      (coefMat D).map star *ᵥ fun t => star (L t.1 t.2) := by
  ext s
  have h : adjointMap D L s.1 s.2 = (coefMat D *ᵥ fun t => L t.1 t.2) s :=
    congrFun (vec_adjointMap D L) s
  rw [h]
  simp only [mulVec, dotProduct, star_sum, star_mul', Matrix.map_apply]

variable {α : Type*} [Fintype α] [DecidableEq α]

theorem liftVec_adjointMap (D : ν → Matrix γ β ℂ) (x : α → ℂ) (L : Matrix γ γ ℂ) :
    liftVec x (adjointMap D L) =
      ((1 : Matrix α α ℂ) ⊗ₖ (coefMat D).map star) *ᵥ liftVec x L := by
  have h := kronecker_mulVec_prod (1 : Matrix α α ℂ) ((coefMat D).map star) x
    (fun t => star (L t.1 t.2))
  rw [one_mulVec, ← conjVec_adjointMap D L] at h
  exact h.symm

theorem liftVecB_adjointMap (D : ν → Matrix γ β ℂ) (x : α → ℂ) (L : Matrix γ γ ℂ) :
    liftVecB x (adjointMap D L) = ((1 : Matrix α α ℂ) ⊗ₖ coefMat D) *ᵥ liftVecB x L := by
  have h := kronecker_mulVec_prod (1 : Matrix α α ℂ) (coefMat D) x (fun t => L t.1 t.2)
  rw [one_mulVec, ← vec_adjointMap D L] at h
  exact h.symm

theorem secondVec_adjointMap (D : ν → Matrix γ β ℂ) (x : α → ℂ) (L : Matrix γ γ ℂ) :
    secondVec x (adjointMap D L) =
      ((1 : Matrix α α ℂ) ⊗ₖ ((1 : Matrix α α ℂ) ⊗ₖ (coefMat D).map star)) *ᵥ secondVec x L := by
  have h := kronecker_mulVec_prod (1 : Matrix α α ℂ)
    ((1 : Matrix α α ℂ) ⊗ₖ (coefMat D).map star) x (liftVec x L)
  rw [one_mulVec, ← liftVec_adjointMap D x L] at h
  exact h.symm

theorem secondVecB_adjointMap (D : ν → Matrix γ β ℂ) (x : α → ℂ) (L : Matrix γ γ ℂ) :
    secondVecB x (adjointMap D L) =
      ((1 : Matrix α α ℂ) ⊗ₖ ((1 : Matrix α α ℂ) ⊗ₖ coefMat D)) *ᵥ secondVecB x L := by
  have h := kronecker_mulVec_prod (1 : Matrix α α ℂ) ((1 : Matrix α α ℂ) ⊗ₖ coefMat D) x
    (liftVecB x L)
  rw [one_mulVec, ← liftVecB_adjointMap D x L] at h
  exact h.symm

end Substitution

section Inputs

variable {α β γ : Type*} [Fintype α] [Fintype γ] [DecidableEq γ]

theorem liftVec_mulVec_left {β' : Type*} (A : Matrix β' α ℂ) (x : α → ℂ) (L : Matrix γ γ ℂ) :
    liftVec (A *ᵥ x) L = (A ⊗ₖ (1 : Matrix (γ × γ) (γ × γ) ℂ)) *ᵥ liftVec x L := by
  have h := kronecker_mulVec_prod A (1 : Matrix (γ × γ) (γ × γ) ℂ) x (fun t => star (L t.1 t.2))
  rw [one_mulVec] at h
  exact h.symm

theorem liftVecB_mulVec_left {β' : Type*} (A : Matrix β' α ℂ) (x : α → ℂ) (L : Matrix γ γ ℂ) :
    liftVecB (A *ᵥ x) L = (A ⊗ₖ (1 : Matrix (γ × γ) (γ × γ) ℂ)) *ᵥ liftVecB x L := by
  have h := kronecker_mulVec_prod A (1 : Matrix (γ × γ) (γ × γ) ℂ) x (fun t => L t.1 t.2)
  rw [one_mulVec] at h
  exact h.symm

/-- The swap of the two indices of `L`: `conj vec Lᴴ = swapMat (vec L)`. -/
def swapMat : Matrix (γ × γ) (γ × γ) ℂ := of fun s t => if t = (s.2, s.1) then 1 else 0

theorem conjVec_conjTranspose (L : Matrix γ γ ℂ) :
    (fun s : γ × γ => star (Lᴴ s.1 s.2)) = swapMat *ᵥ fun t => L t.1 t.2 := by
  ext s
  simp only [conjTranspose_apply, star_star, mulVec, dotProduct, swapMat, of_apply, ite_mul,
    one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]

theorem liftVec_conjTranspose [DecidableEq β] [Fintype β] (y : β → ℂ) (L : Matrix γ γ ℂ) :
    liftVec y Lᴴ = ((1 : Matrix β β ℂ) ⊗ₖ swapMat) *ᵥ liftVecB y L := by
  have h := kronecker_mulVec_prod (1 : Matrix β β ℂ) (swapMat (γ := γ)) y (fun t => L t.1 t.2)
  rw [one_mulVec, ← conjVec_conjTranspose L] at h
  exact h.symm

end Inputs

section Composition

variable {κ ν α β γ : Type*} [Fintype κ] [Fintype ν] [Fintype α] [Fintype β] [Fintype γ]

/-- `xᴴ Φ_N(Y) x = ∑_k (N_k x)ᴴ Y (N_k x)`. -/
theorem dot_adjointMap_eq_sum (N : κ → Matrix β α ℂ) (Y : Matrix β β ℂ) (x : α → ℂ) :
    star x ⬝ᵥ (adjointMap N Y *ᵥ x) = ∑ k, star (N k *ᵥ x) ⬝ᵥ (Y *ᵥ (N k *ᵥ x)) := by
  rw [adjointMap, sum_mulVec, dotProduct_sum]
  exact Finset.sum_congr rfl fun k _ => congruence_quadratic_form (N k) Y x

/-- The Schwarz operator of `D ∘ N`: `S_{D ∘ N}(L) = S_N(L') + Φ_N(KS_D(L)) + Φ_N(KS_D(Lᴴ))`,
`L' = Φ_D(L)`. -/
theorem schwarzOp_comp_left (D : ν → Matrix γ β ℂ) (N : κ → Matrix β α ℂ) (L : Matrix γ γ ℂ) :
    adjointMap (comp D N) (L * Lᴴ + Lᴴ * L) -
        (2 : ℂ) • (adjointMap (comp D N) L * (adjointMap (comp D N) L)ᴴ) =
      (adjointMap N (adjointMap D L * (adjointMap D L)ᴴ + (adjointMap D L)ᴴ * adjointMap D L) -
          (2 : ℂ) • (adjointMap N (adjointMap D L) * (adjointMap N (adjointMap D L))ᴴ)) +
        adjointMap N (adjointMap D (L * Lᴴ) - adjointMap D L * (adjointMap D L)ᴴ) +
        adjointMap N (adjointMap D (Lᴴ * L) - (adjointMap D L)ᴴ * adjointMap D L) := by
  simp only [adjointMap_comp, adjointMap_add, adjointMap_sub]
  abel

variable [DecidableEq β] [DecidableEq γ]

/-- The first-level operator of `Φ_N(KS_D(L))` on `x ⊗ conj vec L`. -/
noncomputable def ksLiftP (N : κ → Matrix β α ℂ) (D : ν → Matrix γ β ℂ) :
    Matrix (α × γ × γ) (α × γ × γ) ℂ :=
  ∑ k, (N k ⊗ₖ (1 : Matrix (γ × γ) (γ × γ) ℂ))ᴴ * (liftedOne D - liftedThree D) *
    (N k ⊗ₖ (1 : Matrix (γ × γ) (γ × γ) ℂ))

/-- The first-level operator of `Φ_N(KS_D(Lᴴ))` on `x ⊗ vec L`. -/
noncomputable def ksLiftQ (N : κ → Matrix β α ℂ) (D : ν → Matrix γ β ℂ) :
    Matrix (α × γ × γ) (α × γ × γ) ℂ :=
  ∑ k, (N k ⊗ₖ (1 : Matrix (γ × γ) (γ × γ) ℂ))ᴴ *
    (((1 : Matrix β β ℂ) ⊗ₖ swapMat)ᴴ * (liftedOne D - liftedThree D) *
      ((1 : Matrix β β ℂ) ⊗ₖ swapMat)) * (N k ⊗ₖ (1 : Matrix (γ × γ) (γ × γ) ℂ))

omit [Fintype α] in
theorem posSemidef_ksLiftP [Finite α] (N : κ → Matrix β α ℂ) {D : ν → Matrix γ β ℂ}
    (hD : IsTracePreserving D) : (ksLiftP N D).PosSemidef :=
  posSemidef_sum _ fun _ _ =>
    (posSemidef_liftedOne_sub_liftedThree hD).conjTranspose_mul_mul_same _

omit [Fintype α] in
theorem posSemidef_ksLiftQ [Finite α] (N : κ → Matrix β α ℂ) {D : ν → Matrix γ β ℂ}
    (hD : IsTracePreserving D) : (ksLiftQ N D).PosSemidef :=
  posSemidef_sum _ fun _ _ =>
    ((posSemidef_liftedOne_sub_liftedThree hD).conjTranspose_mul_mul_same
      _).conjTranspose_mul_mul_same _

omit [DecidableEq β] in
/-- The Kadison-Schwarz form of `D` at an input `y` on the lifted vector `y ⊗ conj vec L`. -/
theorem ks_form (D : ν → Matrix γ β ℂ) (y : β → ℂ) (L : Matrix γ γ ℂ) :
    star y ⬝ᵥ ((adjointMap D (L * Lᴴ) - adjointMap D L * (adjointMap D L)ᴴ) *ᵥ y) =
      star (liftVec y L) ⬝ᵥ ((liftedOne D - liftedThree D) *ᵥ liftVec y L) := by
  rw [sub_mulVec, dotProduct_sub, sub_mulVec, dotProduct_sub, liftedOne_form, liftedThree_form]

/-- The Schwarz value of `D ∘ N` through `N` at `L' = Φ_D(L)` and two first-level squares. -/
theorem schwarzValue_comp_left (N : κ → Matrix β α ℂ) (D : ν → Matrix γ β ℂ) (x : α → ℂ)
    (L : Matrix γ γ ℂ) :
    schwarzValue (comp D N) x L = schwarzValue N x (adjointMap D L) +
      star (liftVec x L) ⬝ᵥ (ksLiftP N D *ᵥ liftVec x L) +
      star (liftVecB x L) ⬝ᵥ (ksLiftQ N D *ᵥ liftVecB x L) := by
  have eT : adjointMap D (Lᴴ * L) - (adjointMap D L)ᴴ * adjointMap D L =
      adjointMap D (Lᴴ * Lᴴᴴ) - adjointMap D Lᴴ * (adjointMap D Lᴴ)ᴴ := by
    rw [conjTranspose_conjTranspose, adjointMap_conjTranspose, conjTranspose_conjTranspose]
  rw [schwarzValue, schwarzValue, schwarzOp_comp_left, add_mulVec, add_mulVec, dotProduct_add,
    dotProduct_add, dot_adjointMap_eq_sum N (adjointMap D (L * Lᴴ) - _),
    dot_adjointMap_eq_sum N (adjointMap D (Lᴴ * L) - _), ksLiftP, ksLiftQ, sum_mulVec,
    sum_mulVec, dotProduct_sum, dotProduct_sum, eT]
  congr 1
  · congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [ks_form, liftVec_mulVec_left, congruence_quadratic_form]
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [ks_form, liftVec_conjTranspose, liftVecB_mulVec_left, congruence_quadratic_form,
      congruence_quadratic_form]

omit [DecidableEq γ] in
theorem secondVec_form (P : Matrix (α × γ × γ) (α × γ × γ) ℂ) [DecidableEq α] (x : α → ℂ)
    (L : Matrix γ γ ℂ) :
    star (secondVec x L) ⬝ᵥ (((1 : Matrix α α ℂ) ⊗ₖ P) *ᵥ secondVec x L) =
      (star x ⬝ᵥ x) * (star (liftVec x L) ⬝ᵥ (P *ᵥ liftVec x L)) :=
  one_kronecker_quadratic_form P x (liftVec x L)

omit [DecidableEq γ] in
theorem secondVecB_form (Q : Matrix (α × γ × γ) (α × γ × γ) ℂ) [DecidableEq α] (x : α → ℂ)
    (L : Matrix γ γ ℂ) :
    star (secondVecB x L) ⬝ᵥ (((1 : Matrix α α ℂ) ⊗ₖ Q) *ᵥ secondVecB x L) =
      (star x ⬝ᵥ x) * (star (liftVecB x L) ⬝ᵥ (Q *ᵥ liftVecB x L)) :=
  one_kronecker_quadratic_form Q x (liftVecB x L)

omit [DecidableEq γ] in
/-- The second level is closed under composition with a channel on the output. -/
theorem levelTwoSOS_comp_left {D : ν → Matrix γ β ℂ} {N : κ → Matrix β α ℂ}
    (hD : IsTracePreserving D) (h : LevelTwoSOS N) : LevelTwoSOS (comp D N) := by
  classical
  obtain ⟨P, Q, hP, hQ, hid⟩ := h
  refine ⟨((1 : Matrix α α ℂ) ⊗ₖ ((1 : Matrix α α ℂ) ⊗ₖ (coefMat D).map star))ᴴ * P *
      ((1 : Matrix α α ℂ) ⊗ₖ ((1 : Matrix α α ℂ) ⊗ₖ (coefMat D).map star)) +
      (1 : Matrix α α ℂ) ⊗ₖ ksLiftP N D,
    ((1 : Matrix α α ℂ) ⊗ₖ ((1 : Matrix α α ℂ) ⊗ₖ coefMat D))ᴴ * Q *
      ((1 : Matrix α α ℂ) ⊗ₖ ((1 : Matrix α α ℂ) ⊗ₖ coefMat D)) +
      (1 : Matrix α α ℂ) ⊗ₖ ksLiftQ N D,
    (hP.conjTranspose_mul_mul_same _).add (posSemidef_one_kronecker (posSemidef_ksLiftP N hD)),
    (hQ.conjTranspose_mul_mul_same _).add (posSemidef_one_kronecker (posSemidef_ksLiftQ N hD)),
    fun x L => ?_⟩
  rw [schwarzValue_comp_left, mul_add, mul_add, hid x (adjointMap D L), secondVec_adjointMap,
    secondVecB_adjointMap, add_mulVec, add_mulVec, dotProduct_add, dotProduct_add,
    congruence_quadratic_form, congruence_quadratic_form, secondVec_form, secondVecB_form]
  abel

end Composition

/-- The second level is invariant under a change of Kraus family with the same Heisenberg map. -/
theorem levelTwoSOS_congr {κ μ α β : Type*} [Fintype κ] [Fintype μ] [Fintype α] [Fintype β]
    {K : κ → Matrix β α ℂ} {K' : μ → Matrix β α ℂ} (h : ∀ X, adjointMap K X = adjointMap K' X) :
    LevelTwoSOS K ↔ LevelTwoSOS K' := by
  simp only [LevelTwoSOS, schwarzValue, h]

/-- The second level on `m` uses is an up-set in the noise on `[0, 3/4]`:
`Φ_{p'}^{⊗m} = Φ_p^{⊗m} ∘ Φ_q^{⊗m}` with `η_q = η_{p'} / η_p`. -/
theorem levelTwoSOS_depolarizing_mono {p p' : ℝ} (h0 : 0 ≤ p) (hpp' : p ≤ p') (hp' : p' ≤ 3 / 4)
    {m : ℕ} (h : LevelTwoSOS (krausPow (depolarizing p) m)) :
    LevelTwoSOS (krausPow (depolarizing p') m) := by
  rcases eq_or_lt_of_le (le_trans hpp' hp') with hp | hp
  · have : p' = p := by linarith
    rw [this]
    exact h
  · have hη : 0 < 1 - 4 * p / 3 := by linarith
    set q := 3 / 4 * (1 - (1 - 4 * p' / 3) / (1 - 4 * p / 3)) with hq
    have hρ0 : 0 ≤ (1 - 4 * p' / 3) / (1 - 4 * p / 3) := div_nonneg (by linarith) hη.le
    have hρ1 : (1 - 4 * p' / 3) / (1 - 4 * p / 3) ≤ 1 := (div_le_one hη).mpr (by linarith)
    have hq0 : 0 ≤ q := by rw [hq]; linarith
    have hq1 : q ≤ 1 := by rw [hq]; linarith
    have hrel : 1 - 4 * p' / 3 = (1 - 4 * p / 3) * (1 - 4 * q / 3) := by
      have hc : (1 - 4 * p / 3) * ((1 - 4 * p' / 3) / (1 - 4 * p / 3)) = 1 - 4 * p' / 3 :=
        mul_div_cancel₀ _ hη.ne'
      rw [hq]
      linear_combination -hc
    have key : ∀ X, adjointMap (krausPow (depolarizing p') m) X =
        adjointMap (comp (krausPow (depolarizing q) m) (krausPow (depolarizing p) m)) X :=
      fun X => by
        rw [adjointMap_comp, ← adjointMap_krausPow_comp]
        exact adjointMap_krausPow_congr (fun Y => (adjointMap_depolarizing_comp h0 (by linarith)
          hq0 hq1 (by linarith) (by linarith) hrel Y).symm) m X
    rw [levelTwoSOS_congr key]
    exact levelTwoSOS_comp_left
      (isTracePreserving_krausPow (depolarizing_isTracePreserving hq0 hq1) m) h

/-- Every tensor power of `D_p` lies in the second level on `[1/4, 3/4]`. -/
theorem levelTwoSOS_of_quarter_le {p : ℝ} (h1 : 1 / 4 ≤ p) (h2 : p ≤ 3 / 4) (m : ℕ) :
    LevelTwoSOS (krausPow (depolarizing p) m) :=
  levelTwoSOS_depolarizing_mono (by norm_num) h1 h2 (levelTwoSOS_quarter m)

end DepolarizingThreshold
