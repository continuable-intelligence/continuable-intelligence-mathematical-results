import DepolarizingThreshold.DecomposableClass

/-! The symmetric law of the decomposable class.

The site permutations act on basis strings by `f ↦ f ∘ σ` and on label strings by `ι ↦ ι ∘ σ`.
The label matrix of `X ∘ (· ∘ σ)` is the label matrix of `X` reindexed by this equivalence
(`labelMatrix_comp`), `coefWPow` is invariant (`coefWPow_comp`) and the swap image is equivariant
(`swapImage_comp`). Averaging a decomposition over `Equiv.Perm (Fin m)` therefore gives a
decomposition with invariant `P` and `Q` (`decomposable_symmetric`). For an invariant `Q` the
pairing with any coefficient function sees only its symmetrization
(`sum_mul_eq_of_invariant`), so the swap condition of the refutation law is needed only after
symmetrization: `not_decomposable_of_symmetric_moment`.

Tactic marks: no `decide`.
-/

set_option autoImplicit false

namespace DepolarizingThreshold

open Matrix

/-- Precomposition with a site permutation, as an equivalence of strings. -/
def compPerm {m : ℕ} {α : Type*} (σ : Equiv.Perm (Fin m)) : (Fin m → α) ≃ (Fin m → α) where
  toFun f := f ∘ σ
  invFun f := f ∘ σ.symm
  left_inv f := by funext i; simp
  right_inv f := by funext i; simp

@[simp] theorem compPerm_apply {m : ℕ} {α : Type*} (σ : Equiv.Perm (Fin m)) (f : Fin m → α) :
    compPerm σ f = f ∘ σ := rfl

/-- Composition with a permutation is injective. -/
theorem comp_perm_eq_iff {m : ℕ} {β : Type*} (σ : Equiv.Perm (Fin m)) (g₁ g₂ : Fin m → β) :
    g₁ ∘ σ = g₂ ∘ σ ↔ g₁ = g₂ :=
  (σ.surjective.injective_comp_right).eq_iff

/-- The moment of a weighted family of label squares. -/
noncomputable def squareMoment {m : ℕ} {K : Type*} [Fintype K] (d : K → ℝ)
    (v : K → (Fin m → Fin 3) → ℝ) (f : Fin m → Fin 5) : ℝ :=
  ∑ k, d k * v k (fun i => pairOne (f i)) * v k (fun i => pairTwo (f i))

/-- The swap transform of a moment, at the scale `9^m`. -/
noncomputable def swapMoment {m : ℕ} (lam : (Fin m → Fin 5) → ℝ) (g : Fin m → Fin 5) : ℝ :=
  ∑ f, lam f * ∏ i, (gammaNine (g i) (f i) : ℝ)

/-- Reindexing a coefficient function by a site permutation reindexes its label matrix. -/
theorem labelMatrix_comp {m : ℕ} (σ : Equiv.Perm (Fin m)) (X : (Fin m → Fin 5) → ℝ) :
    labelMatrix (fun f => X (f ∘ σ)) = (labelMatrix X).submatrix (compPerm σ) (compPerm σ) := by
  ext ι ι'
  simp only [labelMatrix, of_apply, submatrix_apply]
  refine Fintype.sum_equiv (compPerm σ) _ _ fun f => ?_
  have k1 := comp_perm_eq_iff σ (fun i => pairOne (f i)) ι
  have k2 := comp_perm_eq_iff σ (fun i => pairTwo (f i)) ι'
  split_ifs with h1 h2 h2
  · rfl
  · exact (h2 ⟨k1.2 h1.1, k2.2 h1.2⟩).elim
  · exact (h1 ⟨k1.1 h2.1, k2.1 h2.2⟩).elim
  · rfl

/-- The coefficients of `W_m` are invariant under the site permutations. -/
theorem coefWPow_comp {m : ℕ} (σ : Equiv.Perm (Fin m)) (f : Fin m → Fin 5) :
    coefWPow m (f ∘ σ) = coefWPow m f := by
  simp only [coefWPow, Function.comp_apply]
  rw [Equiv.prod_comp σ (fun i => coefOne (f i)), Equiv.prod_comp σ (fun i => coefTwo (f i)),
    Equiv.prod_comp σ (fun i => coefThree (f i))]

/-- The swap image is equivariant under the site permutations. -/
theorem swapImage_comp {m : ℕ} (σ : Equiv.Perm (Fin m)) (Q : (Fin m → Fin 5) → ℝ)
    (f : Fin m → Fin 5) : swapImage (fun g => Q (g ∘ σ)) f = swapImage Q (f ∘ σ) := by
  simp only [swapImage]
  refine Fintype.sum_equiv (compPerm σ) _ _ fun g => ?_
  simp only [compPerm_apply, Function.comp_apply]
  rw [Equiv.prod_comp σ (fun i => (gammaNine (g i) (f i) : ℝ))]

/-- The label matrix of a scaled sum is the scaled sum of the label matrices. -/
theorem labelMatrix_smul_sum {m : ℕ} {ι : Type*} (s : Finset ι) (c : ℝ)
    (X : ι → (Fin m → Fin 5) → ℝ) :
    labelMatrix (fun f => c * ∑ k ∈ s, X k f) = c • ∑ k ∈ s, labelMatrix (X k) := by
  ext a b
  rw [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, Finset.mul_sum]
  simp only [labelMatrix, of_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun f _ => ?_
  split_ifs <;> simp

/-- The swap image of a scaled sum is the scaled sum of the swap images. -/
theorem swapImage_smul_sum {m : ℕ} {ι : Type*} (s : Finset ι) (c : ℝ)
    (X : ι → (Fin m → Fin 5) → ℝ) (f : Fin m → Fin 5) :
    swapImage (fun g => c * ∑ k ∈ s, X k g) f = c * ∑ k ∈ s, swapImage (X k) f := by
  simp only [swapImage, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun g _ => by ring

/-- The number of site permutations is a unit. -/
theorem card_perm_inv_mul {m : ℕ} :
    (Fintype.card (Equiv.Perm (Fin m)) : ℝ)⁻¹ * (Fintype.card (Equiv.Perm (Fin m)) : ℝ) = 1 :=
  inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

/-- The symmetric law: the class has decompositions with invariant `P` and `Q`. -/
theorem decomposable_symmetric {m : ℕ} (h : Decomposable m) :
    ∃ P Q : (Fin m → Fin 5) → ℝ, (labelMatrix P).PosSemidef ∧ (labelMatrix Q).PosSemidef ∧
      (∀ f, (coefWPow m f : ℝ) = P f + swapImage Q f) ∧
      (∀ (σ : Equiv.Perm (Fin m)) f, P (f ∘ σ) = P f) ∧
      ∀ (σ : Equiv.Perm (Fin m)) g, Q (g ∘ σ) = Q g := by
  obtain ⟨P, Q, hP, hQ, hW⟩ := h
  have hc0 : 0 ≤ (Fintype.card (Equiv.Perm (Fin m)) : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
  have hinv : ∀ (X : (Fin m → Fin 5) → ℝ) (τ : Equiv.Perm (Fin m)) (f : Fin m → Fin 5),
      ∑ σ : Equiv.Perm (Fin m), X ((f ∘ τ) ∘ σ) = ∑ σ : Equiv.Perm (Fin m), X (f ∘ σ) := by
    intro X τ f
    exact Fintype.sum_equiv (Equiv.mulLeft τ) _ _ fun σ => by
      rw [Equiv.coe_mulLeft, Equiv.Perm.coe_mul]
      rfl
  refine ⟨fun f => (Fintype.card (Equiv.Perm (Fin m)) : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin m), P (f ∘ σ),
    fun g => (Fintype.card (Equiv.Perm (Fin m)) : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin m), Q (g ∘ σ),
    ?_, ?_, ?_, ?_, ?_⟩
  · rw [labelMatrix_smul_sum (Finset.univ : Finset (Equiv.Perm (Fin m))) _
      (fun σ f => P (f ∘ σ))]
    refine PosSemidef.smul (posSemidef_sum _ fun σ _ => ?_) hc0
    rw [labelMatrix_comp]
    exact (posSemidef_submatrix_equiv (compPerm σ)).mpr hP
  · rw [labelMatrix_smul_sum (Finset.univ : Finset (Equiv.Perm (Fin m))) _
      (fun σ g => Q (g ∘ σ))]
    refine PosSemidef.smul (posSemidef_sum _ fun σ _ => ?_) hc0
    rw [labelMatrix_comp]
    exact (posSemidef_submatrix_equiv (compPerm σ)).mpr hQ
  · intro f
    rw [swapImage_smul_sum (Finset.univ : Finset (Equiv.Perm (Fin m))) _
      (fun σ g => Q (g ∘ σ))]
    have hσ : ∀ σ : Equiv.Perm (Fin m),
        (coefWPow m f : ℝ) = P (f ∘ σ) + swapImage (fun g => Q (g ∘ σ)) f := by
      intro σ
      rw [swapImage_comp, ← hW (f ∘ σ), coefWPow_comp]
    calc (coefWPow m f : ℝ)
        = (Fintype.card (Equiv.Perm (Fin m)) : ℝ)⁻¹ *
            ∑ _σ : Equiv.Perm (Fin m), (coefWPow m f : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc, card_perm_inv_mul,
            one_mul]
      _ = (Fintype.card (Equiv.Perm (Fin m)) : ℝ)⁻¹ *
            ∑ σ : Equiv.Perm (Fin m), (P (f ∘ σ) + swapImage (fun g => Q (g ∘ σ)) f) := by
          rw [Finset.sum_congr rfl fun σ _ => hσ σ]
      _ = _ := by rw [Finset.sum_add_distrib, mul_add]
  · intro τ f
    simp only
    rw [hinv P τ f]
  · intro τ g
    simp only
    rw [hinv Q τ g]

/-- For an invariant `Q`, the pairing with `Y` sees only the symmetrization of `Y`. -/
theorem sum_mul_eq_of_invariant {m : ℕ} (Q Y : (Fin m → Fin 5) → ℝ)
    (hQ : ∀ (σ : Equiv.Perm (Fin m)) g, Q (g ∘ σ) = Q g) :
    ∑ g, Q g * Y g = (Fintype.card (Equiv.Perm (Fin m)) : ℝ)⁻¹ *
      ∑ g, Q g * ∑ σ : Equiv.Perm (Fin m), Y (g ∘ σ) := by
  have hσ : ∀ σ : Equiv.Perm (Fin m), ∑ g, Q g * Y (g ∘ σ) = ∑ g, Q g * Y g := fun σ =>
    Fintype.sum_equiv (compPerm σ) _ _ fun g => by rw [compPerm_apply, hQ σ g]
  have hcomm : ∑ g, Q g * ∑ σ : Equiv.Perm (Fin m), Y (g ∘ σ) =
      ∑ σ : Equiv.Perm (Fin m), ∑ g, Q g * Y (g ∘ σ) := by
    simp only [Finset.mul_sum]
    exact Finset.sum_comm
  rw [hcomm, Finset.sum_congr rfl fun σ _ => hσ σ, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, ← mul_assoc, card_perm_inv_mul, one_mul]

/-- A weighted family of label squares pairs nonnegatively with a coefficient function whose label
matrix is positive semidefinite. -/
theorem squareMoment_pairing_nonneg {m : ℕ} {K : Type*} [Fintype K] (d : K → ℝ)
    (v : K → (Fin m → Fin 3) → ℝ) (hd : ∀ k, 0 ≤ d k) (X : (Fin m → Fin 5) → ℝ)
    (hX : (labelMatrix X).PosSemidef) : 0 ≤ ∑ f, squareMoment d v f * X f := by
  have hsum : ∑ f, squareMoment d v f * X f =
      ∑ k, d k * (star (v k) ⬝ᵥ (labelMatrix X *ᵥ v k)) := by
    simp only [squareMoment, label_square_pairing, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun f _ => by ring
  rw [hsum]
  exact Finset.sum_nonneg fun k _ => mul_nonneg (hd k) (hX.dotProduct_mulVec_nonneg (v k))

/-- The pairing of a moment with `W_m = P + Γ^{⊗m} Q` splits into the two sides. -/
theorem pairing_split {m : ℕ} (lam P Q : (Fin m → Fin 5) → ℝ)
    (hW : ∀ f, (coefWPow m f : ℝ) = P f + swapImage Q f) :
    ∑ f, lam f * (coefWPow m f : ℝ) = ∑ f, lam f * P f + ∑ g, Q g * swapMoment lam g := by
  simp only [hW, mul_add, Finset.sum_add_distrib, swapImage, swapMoment, Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun f _ => by ring

/-- The refutation law with the swap condition after symmetrization: a weighted family of label
squares whose swap transform has, after averaging over the site permutations, the
symmetrization of a second weighted family of label squares, and whose pairing with `W_m` is
negative, refutes the class. -/
theorem not_decomposable_of_symmetric_moment {m : ℕ} {K L : Type*} [Fintype K] [Fintype L]
    (d : K → ℝ) (v : K → (Fin m → Fin 3) → ℝ) (e : L → ℝ) (u : L → (Fin m → Fin 3) → ℝ)
    (hd : ∀ k, 0 ≤ d k) (he : ∀ l, 0 ≤ e l)
    (hswap : ∀ g : Fin m → Fin 5, ∑ σ : Equiv.Perm (Fin m), swapMoment (squareMoment d v) (g ∘ σ) =
      ∑ σ : Equiv.Perm (Fin m), squareMoment e u (g ∘ σ))
    (hneg : ∑ f, squareMoment d v f * (coefWPow m f : ℝ) < 0) : ¬ Decomposable m := by
  intro h
  obtain ⟨P, Q, hP, hQ, hW, -, hQi⟩ := decomposable_symmetric h
  have h1 := pairing_split (squareMoment d v) P Q hW
  have h2 : ∑ g, Q g * swapMoment (squareMoment d v) g = ∑ g, Q g * squareMoment e u g := by
    rw [sum_mul_eq_of_invariant Q _ hQi, sum_mul_eq_of_invariant Q (squareMoment e u) hQi]
    simp only [hswap]
  have h3 := squareMoment_pairing_nonneg d v hd P hP
  have h4 : 0 ≤ ∑ g, Q g * squareMoment e u g := by
    have := squareMoment_pairing_nonneg e u he Q hQ
    simpa only [mul_comm] using this
  linarith


/-! ### The generating form

The label counts `labelCount g = Σᵢ single (g i) 1` are invariant under the site permutations and
determine a string up to a permutation (`exists_perm_of_labelCount_eq`, by the fibre equivalence).
The symmetrization of `Y` at `g` is the count of the stabilizer of `g` times the sum of `Y` over
the strings with the label counts of `g` (`sum_perm_comp_eq`), which is the coefficient of the
generating polynomial `Σ_g Y g ∏ᵢ x (g i)` at the label counts of `g`. Equal generating functions
therefore give equal symmetrizations (`sum_perm_eq_of_eval_eq`, by `MvPolynomial.funext`). The
generating function of the swap transform is the substitution `x ↦ (Σ_a gammaNine a c x_a)_c`
(`swapMoment_generating`), so the refutation law needs one polynomial identity
(`not_decomposable_of_generating`).
-/

/-- The label counts of a basis string. -/
noncomputable def labelCount {m : ℕ} (g : Fin m → Fin 5) : Fin 5 →₀ ℕ :=
  ∑ i, Finsupp.single (g i) 1

theorem labelCount_comp {m : ℕ} (σ : Equiv.Perm (Fin m)) (g : Fin m → Fin 5) :
    labelCount (g ∘ σ) = labelCount g :=
  Equiv.sum_comp σ (fun i => Finsupp.single (g i) 1)

theorem labelCount_apply {m : ℕ} (g : Fin m → Fin 5) (a : Fin 5) :
    labelCount g a = (Finset.univ.filter fun i => g i = a).card := by
  rw [labelCount, Finsupp.finsetSum_apply, Finset.card_filter]
  exact Finset.sum_congr rfl fun i _ => Finsupp.single_apply

/-- Two strings with the same label counts differ by a site permutation. -/
theorem exists_perm_of_labelCount_eq {m : ℕ} {g h : Fin m → Fin 5}
    (hc : labelCount h = labelCount g) : ∃ σ : Equiv.Perm (Fin m), h = g ∘ σ := by
  have hcard : ∀ a, Fintype.card {i // h i = a} = Fintype.card {i // g i = a} := by
    intro a
    rw [Fintype.card_subtype, Fintype.card_subtype, ← labelCount_apply, ← labelCount_apply, hc]
  exact ⟨Equiv.ofFiberEquiv fun a => Fintype.equivOfCardEq (hcard a),
    funext fun i => (Equiv.ofFiberEquiv_map _ i).symm⟩

/-- The count of site permutations carrying `g` to `h`. -/
theorem sum_perm_indicator {m : ℕ} (g h : Fin m → Fin 5) :
    (∑ σ : Equiv.Perm (Fin m), if g ∘ σ = h then (1 : ℝ) else 0) =
      if labelCount h = labelCount g then
        ∑ σ : Equiv.Perm (Fin m), if g ∘ σ = g then (1 : ℝ) else 0
      else 0 := by
  split_ifs with hc
  · obtain ⟨ρ, rfl⟩ := exists_perm_of_labelCount_eq hc
    refine Fintype.sum_equiv (Equiv.mulRight ρ⁻¹) _ _ fun σ => ?_
    have key : (g ∘ ⇑(σ * ρ⁻¹) = g) ↔ (g ∘ ⇑σ = g ∘ ⇑ρ) := by
      constructor
      · intro hσ
        funext i
        have := congrFun hσ (ρ i)
        simpa [Equiv.Perm.mul_apply] using this
      · intro hσ
        funext i
        have := congrFun hσ (ρ⁻¹ i)
        simpa [Equiv.Perm.mul_apply] using this
    have key' : (g ∘ ⇑((Equiv.mulRight ρ⁻¹) σ) = g) ↔ (g ∘ ⇑σ = g ∘ ⇑ρ) := key
    split_ifs with h1 h2 h2
    · rfl
    · exact (h2 (key'.2 h1)).elim
    · exact (h1 (key'.1 h2)).elim
    · rfl
  · refine Finset.sum_eq_zero fun σ _ => if_neg fun hσ => hc ?_
    rw [← hσ, labelCount_comp]

/-- The symmetrization at `g` is the stabilizer count times the sum over the label counts of
`g`. -/
theorem sum_perm_comp_eq {m : ℕ} (Z : (Fin m → Fin 5) → ℝ) (g : Fin m → Fin 5) :
    ∑ σ : Equiv.Perm (Fin m), Z (g ∘ σ) =
      (∑ σ : Equiv.Perm (Fin m), if g ∘ σ = g then (1 : ℝ) else 0) *
        ∑ h, if labelCount h = labelCount g then Z h else 0 := by
  have h1 : ∀ σ : Equiv.Perm (Fin m),
      Z (g ∘ σ) = ∑ h, (if g ∘ σ = h then (1 : ℝ) else 0) * Z h := by
    intro σ
    rw [Finset.sum_eq_single (g ∘ σ)]
    · simp
    · intro b _ hb
      rw [if_neg (Ne.symm hb), zero_mul]
    · simp
  rw [Finset.sum_congr rfl fun σ _ => h1 σ, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [← Finset.sum_mul, sum_perm_indicator]
  split_ifs <;> simp

/-- Evaluation of the monomial at the label counts of a string. -/
theorem eval_monomial_labelCount {m : ℕ} (g : Fin m → Fin 5) (a : ℝ) (x : Fin 5 → ℝ) :
    MvPolynomial.eval x (MvPolynomial.monomial (labelCount g) a) = a * ∏ i, x (g i) := by
  rw [labelCount, MvPolynomial.monomial_sum_index, map_mul, MvPolynomial.eval_C, map_prod]
  congr 1
  exact Finset.prod_congr rfl fun i _ => by simp [MvPolynomial.eval_monomial]

/-- Equal generating functions give equal symmetrizations. -/
theorem sum_perm_eq_of_eval_eq {m : ℕ} (Y Y' : (Fin m → Fin 5) → ℝ)
    (hev : ∀ x : Fin 5 → ℝ, ∑ g, Y g * ∏ i, x (g i) = ∑ g, Y' g * ∏ i, x (g i))
    (g : Fin m → Fin 5) :
    ∑ σ : Equiv.Perm (Fin m), Y (g ∘ σ) = ∑ σ : Equiv.Perm (Fin m), Y' (g ∘ σ) := by
  have hp : (∑ h, MvPolynomial.monomial (labelCount h) (Y h) : MvPolynomial (Fin 5) ℝ) =
      ∑ h, MvPolynomial.monomial (labelCount h) (Y' h) := by
    refine MvPolynomial.funext fun x => ?_
    simp only [map_sum, eval_monomial_labelCount]
    exact hev x
  have hc := congrArg (MvPolynomial.coeff (labelCount g)) hp
  simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial] at hc
  rw [sum_perm_comp_eq Y g, sum_perm_comp_eq Y' g, hc]

/-- The generating function of the swap transform is a linear substitution. -/
theorem swapMoment_generating {m : ℕ} (lam : (Fin m → Fin 5) → ℝ) (x : Fin 5 → ℝ) :
    ∑ g, swapMoment lam g * ∏ i, x (g i) =
      ∑ f, lam f * ∏ i, ∑ a, (gammaNine a (f i) : ℝ) * x a := by
  simp only [swapMoment, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [Fintype.prod_sum (fun i a => (gammaNine a (f i) : ℝ) * x a), Finset.mul_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [Finset.prod_mul_distrib]
  ring

/-- The refutation law in generating form: one polynomial identity in `x : Fin 5 → ℝ` between the
substituted generating function of the first family of label squares and the generating
function of the second, with a negative pairing with `W_m`, refutes the class. -/
theorem not_decomposable_of_generating {m : ℕ} {K L : Type*} [Fintype K] [Fintype L]
    (d : K → ℝ) (v : K → (Fin m → Fin 3) → ℝ) (e : L → ℝ) (u : L → (Fin m → Fin 3) → ℝ)
    (hd : ∀ k, 0 ≤ d k) (he : ∀ l, 0 ≤ e l)
    (hgen : ∀ x : Fin 5 → ℝ,
      ∑ f, squareMoment d v f * ∏ i, ∑ a, (gammaNine a (f i) : ℝ) * x a =
        ∑ g, squareMoment e u g * ∏ i, x (g i))
    (hneg : ∑ f, squareMoment d v f * (coefWPow m f : ℝ) < 0) : ¬ Decomposable m :=
  not_decomposable_of_symmetric_moment d v e u hd he
    (sum_perm_eq_of_eval_eq _ _ fun x => by rw [swapMoment_generating]; exact hgen x) hneg

end DepolarizingThreshold
