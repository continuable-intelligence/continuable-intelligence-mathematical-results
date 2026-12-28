import DepolarizingThreshold.DecomposableSixNoise

/-! The generating law of the decomposable class of a triple.

The generating function of a coefficient function `X` on basis strings is
`G_X(x) = Σ_f X f ∏ᵢ x (f i)`. For the product target of a triple it is a sum of `m`-th powers of
site pairings (`generating_prod`), and for a swap image it is the generating function of the swap
argument at the substituted point `(Σ_c gammaNine d c x_c)_d` (`swapImage_generating`).

The law `decomposableWith_of_generating`: coefficient functions `P₀`, `Q₀` with positive
semidefinite label matrices whose generating functions satisfy one polynomial identity
`G_target(x) = G_{P₀}(x) + G_{Q₀}(Γ x)` give a member of `DecomposableWith`. Equal generating
functions give equal symmetrizations (`sum_perm_eq_of_eval_eq`); the target is invariant under the
site permutations, the swap image is equivariant (`swapImage_comp`) and the label matrices of the
averages stay positive (`labelMatrix_comp`). No permutation invariance of `P₀`, `Q₀` is asked.

With families of block vectors (`blockFamily`, `blockFamily_generating`) the law needs exact
`L D Lᵀ` tables with nonnegative pivots and one identity between `blockPoly` polynomials:
`decomposableWith_of_blocks`.

Tactic marks: no `decide`.
-/

set_option autoImplicit false

namespace DepolarizingThreshold

open Matrix

/-- The generating function of a product over the sites is the power of the site pairing. -/
theorem generating_prod {m : ℕ} (y x : Fin 5 → ℝ) :
    ∑ f : Fin m → Fin 5, (∏ i, y (f i)) * ∏ i, x (f i) = (∑ c, y c * x c) ^ m := by
  have h : (∑ c, y c * x c) ^ m = ∏ _i : Fin m, ∑ c, y c * x c := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [h, Fintype.prod_sum (fun _ c => y c * x c)]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [Finset.prod_mul_distrib]

/-- The generating function of a swap image is the generating function of its argument at the
substituted point. -/
theorem swapImage_generating {m : ℕ} (Q : (Fin m → Fin 5) → ℝ) (x : Fin 5 → ℝ) :
    ∑ f, swapImage Q f * ∏ i, x (f i) =
      ∑ g, Q g * ∏ i, ∑ c, (gammaNine (g i) c : ℝ) * x c := by
  simp only [swapImage, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [Fintype.prod_sum (fun i c => (gammaNine (g i) c : ℝ) * x c), Finset.mul_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [Finset.prod_mul_distrib]
  ring

/-- The generating law: positive label matrices and one polynomial identity between generating
functions give a member of the decomposable class of the triple. -/
theorem decomposableWith_of_generating {y₁ y₂ y₃ : Fin 5 → ℝ} {m : ℕ}
    (P Q : (Fin m → Fin 5) → ℝ) (hP : (labelMatrix P).PosSemidef)
    (hQ : (labelMatrix Q).PosSemidef)
    (hgen : ∀ x : Fin 5 → ℝ,
      (∑ c, y₁ c * x c) ^ m + (∑ c, y₂ c * x c) ^ m - 2 * (∑ c, y₃ c * x c) ^ m =
        ∑ f, P f * ∏ i, x (f i) + ∑ g, Q g * ∏ i, ∑ c, (gammaNine (g i) c : ℝ) * x c) :
    DecomposableWith y₁ y₂ y₃ m := by
  obtain ⟨T, hT⟩ : ∃ T : (Fin m → Fin 5) → ℝ,
      ∀ f, T f = (∏ i, y₁ (f i)) + (∏ i, y₂ (f i)) - 2 * ∏ i, y₃ (f i) := ⟨_, fun _ => rfl⟩
  have hev : ∀ x : Fin 5 → ℝ, ∑ f, T f * ∏ i, x (f i) =
      ∑ f, (P f + swapImage Q f) * ∏ i, x (f i) := by
    intro x
    have e1 : ∑ f, T f * ∏ i, x (f i) =
        (∑ c, y₁ c * x c) ^ m + (∑ c, y₂ c * x c) ^ m - 2 * (∑ c, y₃ c * x c) ^ m := by
      rw [← generating_prod y₁ x, ← generating_prod y₂ x, ← generating_prod y₃ x,
        Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [hT f]
      ring
    have e2 : ∑ f, (P f + swapImage Q f) * ∏ i, x (f i) =
        ∑ f, P f * ∏ i, x (f i) + ∑ g, Q g * ∏ i, ∑ c, (gammaNine (g i) c : ℝ) * x c := by
      rw [← swapImage_generating Q x, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun f _ => ?_
      ring
    rw [e1, e2, hgen x]
  have hTinv : ∀ (σ : Equiv.Perm (Fin m)) (f : Fin m → Fin 5), T (f ∘ σ) = T f := by
    intro σ f
    rw [hT, hT]
    simp only [Function.comp_apply]
    rw [Equiv.prod_comp σ (fun i => y₁ (f i)), Equiv.prod_comp σ (fun i => y₂ (f i)),
      Equiv.prod_comp σ (fun i => y₃ (f i))]
  have hc0 : 0 ≤ (Fintype.card (Equiv.Perm (Fin m)) : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
  refine ⟨fun f => (Fintype.card (Equiv.Perm (Fin m)) : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin m), P (f ∘ σ),
    fun g => (Fintype.card (Equiv.Perm (Fin m)) : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin m), Q (g ∘ σ),
    ?_, ?_, fun f => ?_⟩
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
  · rw [swapImage_smul_sum (Finset.univ : Finset (Equiv.Perm (Fin m))) _
      (fun σ g => Q (g ∘ σ))]
    have h1 : ∑ σ : Equiv.Perm (Fin m), T (f ∘ σ) =
        ∑ σ : Equiv.Perm (Fin m), (P (f ∘ σ) + swapImage Q (f ∘ σ)) :=
      sum_perm_eq_of_eval_eq T (fun f => P f + swapImage Q f) hev f
    have h2 : ∑ σ : Equiv.Perm (Fin m), T (f ∘ σ) =
        (Fintype.card (Equiv.Perm (Fin m)) : ℝ) * T f := by
      rw [Finset.sum_congr rfl fun σ _ => hTinv σ f, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul]
    have h3 : ∑ σ : Equiv.Perm (Fin m), (P (f ∘ σ) + swapImage Q (f ∘ σ)) =
        ∑ σ : Equiv.Perm (Fin m), P (f ∘ σ) +
          ∑ σ : Equiv.Perm (Fin m), swapImage (fun g => Q (g ∘ σ)) f := by
      rw [Finset.sum_add_distrib]
      congr 1
      exact Finset.sum_congr rfl fun σ _ => (swapImage_comp σ Q f).symm
    calc (∏ i, y₁ (f i)) + (∏ i, y₂ (f i)) - 2 * ∏ i, y₃ (f i) = T f := (hT f).symm
      _ = (Fintype.card (Equiv.Perm (Fin m)) : ℝ)⁻¹ *
            ((Fintype.card (Equiv.Perm (Fin m)) : ℝ) * T f) := by
          rw [← mul_assoc, card_perm_inv_mul, one_mul]
      _ = _ := by rw [← h2, h1, h3, mul_add]

/-- The generating law for families of block vectors: exact `L D Lᵀ` tables with nonnegative
pivots and one identity `s G_target(x) = blockPoly ZP x + blockPoly ZQ (Γ x)` give a member of the
decomposable class of the triple. -/
theorem decomposableWith_of_blocks {y₁ y₂ y₃ : Fin 5 → ℝ} {m B n : ℕ} (J R Q : Fin B → ℕ)
    (hm : ∀ b, 2 * J b + R b + Q b = m) (pivP pivQ : Fin B → Fin n → ℚ)
    (lowP lowQ : Fin B → Fin n → Fin n → ℚ) (ZP ZQ : Fin B → Fin n → Fin n → ℤ) (s : ℕ)
    (hs : 0 < s) (hpP : ∀ b l, 0 ≤ pivP b l) (hpQ : ∀ b l, 0 ≤ pivQ b l)
    (hZP : ∀ b a a', ∑ l, pivP b l * lowP b a l * lowP b a' l = ZP b a a')
    (hZQ : ∀ b a a', ∑ l, pivQ b l * lowQ b a l * lowQ b a' l = ZQ b a a')
    (hgen : ∀ x : Fin 5 → ℝ,
      (s : ℝ) * ((∑ c, y₁ c * x c) ^ m + (∑ c, y₂ c * x c) ^ m - 2 * (∑ c, y₃ c * x c) ^ m) =
        blockPoly ZP J R Q x + blockPoly ZQ J R Q (fun d => ∑ c, (gammaNine d c : ℝ) * x c)) :
    DecomposableWith y₁ y₂ y₃ m := by
  have hs' : (0 : ℝ) < s := Nat.cast_pos.mpr hs
  refine decomposableWith_of_generating
    (fun f => (s : ℝ)⁻¹ * squareMoment (fun k : Fin B × Fin n => (pivP k.1 k.2 : ℝ))
      (blockFamily J R Q lowP) f)
    (fun g => (s : ℝ)⁻¹ * squareMoment (fun k : Fin B × Fin n => (pivQ k.1 k.2 : ℝ))
      (blockFamily J R Q lowQ) g) ?_ ?_ fun x => ?_
  · rw [labelMatrix_mul]
    exact (posSemidef_labelMatrix_of_squares _ _ fun k => by exact_mod_cast hpP k.1 k.2).smul
      (inv_nonneg.mpr hs'.le)
  · rw [labelMatrix_mul]
    exact (posSemidef_labelMatrix_of_squares _ _ fun k => by exact_mod_cast hpQ k.1 k.2).smul
      (inv_nonneg.mpr hs'.le)
  · have hgP := blockFamily_generating J R Q hm pivP lowP ZP hZP x
    have hgQ := blockFamily_generating J R Q hm pivQ lowQ ZQ hZQ
      (fun d => ∑ c, (gammaNine d c : ℝ) * x c)
    beta_reduce at hgQ
    have e1 : ∑ f : Fin m → Fin 5, (s : ℝ)⁻¹ *
        squareMoment (fun k : Fin B × Fin n => (pivP k.1 k.2 : ℝ)) (blockFamily J R Q lowP) f *
          ∏ i, x (f i) = (s : ℝ)⁻¹ * blockPoly ZP J R Q x := by
      rw [← hgP, Finset.mul_sum]
      exact Finset.sum_congr rfl fun f _ => by ring
    have e2 : ∑ g : Fin m → Fin 5, (s : ℝ)⁻¹ *
        squareMoment (fun k : Fin B × Fin n => (pivQ k.1 k.2 : ℝ)) (blockFamily J R Q lowQ) g *
          ∏ i, ∑ c, (gammaNine (g i) c : ℝ) * x c =
        (s : ℝ)⁻¹ * blockPoly ZQ J R Q (fun d => ∑ c, (gammaNine d c : ℝ) * x c) := by
      rw [← hgQ, Finset.mul_sum]
      exact Finset.sum_congr rfl fun g _ => by ring
    rw [e1, e2, ← mul_add, ← hgen x, ← mul_assoc, inv_mul_cancel₀ hs'.ne', one_mul]

end DepolarizingThreshold
