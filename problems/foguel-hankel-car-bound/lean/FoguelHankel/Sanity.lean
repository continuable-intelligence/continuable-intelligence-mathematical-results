import FoguelHankel.Main

set_option autoImplicit false

/-!
# Checks of the definitions
-/

namespace FoguelHankel

open Finset Matrix

/-- The canonical anticommutation relations with the one index `0` are met by `[[0, 1], [0, 0]]`. -/
theorem isCAR_example : IsCAR {0} fun k : ℕ =>
    if k = 0 then !![(0 : ℂ), 1; 0, 0] else (0 : Matrix (Fin 2) (Fin 2) ℂ) := by
  refine ⟨fun k hk l hl => ?_, fun k hk l hl => ?_,
    fun k hk => if_neg fun h => hk (mem_singleton.2 h)⟩
  · obtain rfl := mem_singleton.1 hk
    obtain rfl := mem_singleton.1 hl
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  · obtain rfl := mem_singleton.1 hk
    obtain rfl := mem_singleton.1 hl
    simp only [if_true]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, conjTranspose_apply, Fin.sum_univ_two]

/-- The zero family is `ℓ²`-contractive: the hypothesis of the first part is satisfiable for every
`H`. -/
theorem isRow_zero (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] :
    IsRow fun _ : ℕ => (0 : H →L[ℂ] H) := fun s b => by
  simp only [smul_zero, sum_const_zero, norm_zero]
  exact (by norm_num : ((0 : ℝ) ^ 2 = 0)).le.trans (sum_nonneg fun _ _ => by positivity)

/-- An `ℓ²`-contractive family consists of contractions. -/
theorem IsRow.norm_le {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {C : ℕ → H →L[ℂ] H} (hC : IsRow C) (k : ℕ) : ‖C k‖ ≤ 1 := by
  have h := hC {k} fun _ => 1
  simp only [sum_singleton, one_smul, norm_one, one_pow] at h
  nlinarith [norm_nonneg (C k)]

/-- For `L = ∞` every coefficient sequence fits. -/
theorem fits_top (α : ℕ → ℂ) : Fits ⊤ α := fun k hk => absurd (ENat.natCast_lt_top (k + 1)) hk

/-- For finite `L` the coefficients vanish from `L - 1` on. -/
theorem fits_coe (l : ℕ) (α : ℕ → ℂ) : Fits (l + 1 : ℕ) α ↔ ∀ k, l ≤ k → α k = 0 := by
  refine ⟨fun h k hk => h k ?_, fun h k hk => h k ?_⟩
  · rw [Nat.cast_lt]; omega
  · rw [Nat.cast_lt] at hk; omega

/-- A contraction has every similarity constant from `1` on. -/
theorem isSimilar_of_norm_le {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {T : E →L[ℂ] E} (hT : ‖T‖ ≤ 1) : IsSimilar T 1 := by
  refine ⟨ContinuousLinearEquiv.refl ℂ E, ?_, ?_⟩
  · have h : ‖(ContinuousLinearMap.id ℂ E)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
    change ‖ContinuousLinearMap.id ℂ E‖ * ‖ContinuousLinearMap.id ℂ E‖ ≤ 1
    nlinarith [norm_nonneg (ContinuousLinearMap.id ℂ E)]
  · change ‖(ContinuousLinearMap.id ℂ E) ∘L T ∘L (ContinuousLinearMap.id ℂ E)‖ ≤ 1
    simpa using hT

/-- A similarity constant of an operator on a nonzero space is at least `1`. -/
theorem IsSimilar.one_le {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [Nontrivial E]
    {T : E →L[ℂ] E} {κ : ℝ} (h : IsSimilar T κ) : 1 ≤ κ := by
  obtain ⟨V, hV, -⟩ := h
  refine le_trans ?_ hV
  have h1 : (V.symm : E →L[ℂ] E) ∘L (V : E →L[ℂ] E) = ContinuousLinearMap.id ℂ E := by simp
  have h2 := ContinuousLinearMap.opNorm_comp_le (V.symm : E →L[ℂ] E) (V : E →L[ℂ] E)
  rw [h1, ContinuousLinearMap.norm_id, mul_comm] at h2
  exact h2

/-- The coefficients of one index: `α_k = 1` and `α_i = 0` otherwise have the energy `(k+1)²`. -/
theorem energy_single (k : ℕ) : energy (Pi.single k 1) = ((k : ℝ) + 1) ^ 2 := by
  rw [energy, tsum_eq_single k fun i hi => by simp [hi]]
  simp

/-- The dimension of the space for finite `L`. -/
theorem finrank_pair (l : ℕ) (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] :
    Module.finrank ℂ (Pair (l : ℕ∞) H) = 2 * (l * Module.finrank ℂ H) := by
  let e : Idx (l : ℕ∞) ≃ Fin l :=
    { toFun := fun i => ⟨i, by exact_mod_cast i.2⟩
      invFun := fun i => ⟨i, by exact_mod_cast i.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have : Fintype (Idx (l : ℕ∞)) := Fintype.ofEquiv _ e.symm
  have h1 : Module.finrank ℂ (Seq (l : ℕ∞) H) = l * Module.finrank ℂ H := by
    rw [(lpPiLpₗᵢ (p := 2) (fun _ : Idx (l : ℕ∞) => H) ℂ).toLinearEquiv.finrank_eq,
      (WithLp.linearEquiv 2 ℂ (Idx (l : ℕ∞) → H)).finrank_eq, Module.finrank_pi_fintype]
    simp [Fintype.card_congr e]
  have : FiniteDimensional ℂ (Seq (l : ℕ∞) H) :=
    (lpPiLpₗᵢ (p := 2) (fun _ : Idx (l : ℕ∞) => H) ℂ).symm.toLinearEquiv.finiteDimensional
  rw [(WithLp.linearEquiv 2 ℂ (Seq (l : ℕ∞) H × Seq (l : ℕ∞) H)).finrank_eq,
    Module.finrank_prod, h1]
  ring

/-- With the generators of indices `2^j - 1` only and the least length, the operators of the fourth
part act on a space of dimension `(2^m + 1) 2^{m+2}`. -/
theorem finrank_dyadic (m : ℕ) : Module.finrank ℂ (Pair ((2 ^ m + 1 : ℕ) : ℕ∞)
    (EuclideanSpace ℂ (Fin (2 ^ (dyadicSet m).card)))) = (2 ^ m + 1) * 2 ^ (m + 2) := by
  have hcard : (dyadicSet m).card = m + 1 := by
    rw [dyadicSet, card_image_of_injective, card_range]
    intro i j hij
    have h1 : 1 ≤ 2 ^ i := Nat.one_le_two_pow
    have h2 : 1 ≤ 2 ^ j := Nat.one_le_two_pow
    have hij' : 2 ^ i - 1 = 2 ^ j - 1 := hij
    exact Nat.pow_right_injective (le_refl 2) (show 2 ^ i = 2 ^ j by omega)
  rw [finrank_pair, finrank_euclideanSpace, Fintype.card_fin, hcard]
  ring

/-- One object satisfies the hypotheses of all parts: CAR matrices with the indices `0, 1`, infinite
length and the dyadic coefficients. -/
theorem statement_witness :
    (∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (C : ℕ → H →L[ℂ] H) (_ : IsRow C) (L : ℕ∞) (α : ℕ → ℂ) (_ : Fits L α)
      (_ : Summable fun k : ℕ => ((k : ℝ) + 1) ^ 2 * ‖α k‖ ^ 2)
      (R : Pair L H →L[ℂ] Pair L H) (_ : IsFoguelHankel C α R), True) ∧
    (∃ (D : Type) (_ : Fintype D) (_ : DecidableEq D) (_ : Nonempty D) (K : Finset ℕ)
      (c : ℕ → Matrix D D ℂ) (_ : IsCAR K c), (∃ (_ : Finset ℕ) (_ : ℕ → ℂ), True) ∧
      ∃ (L : ℕ∞) (α : ℕ → ℂ) (_ : Fits L α) (_ : ∀ k, k ∉ K → α k = 0)
        (R : Pair L (EuclideanSpace ℂ D) →L[ℂ] Pair L (EuclideanSpace ℂ D))
        (_ : IsFoguelHankel (ops c) α R) (κ : ℝ) (_ : IsSimilar R κ), True) ∧
    (∃ _ : Finset ℕ, True) ∧
    ∃ (m : ℕ) (D : Type) (_ : Fintype D) (_ : DecidableEq D) (_ : Nonempty D) (K : Finset ℕ)
      (c : ℕ → Matrix D D ℂ) (_ : IsCAR K c) (_ : K ⊆ Finset.range (2 ^ m)) (L : ℕ∞)
      (_ : ((2 ^ m : ℕ) : ℕ∞) < L),
      (∃ (α : ℕ → ℂ) (_ : ∀ k, k ∉ K → α k = 0) (_ : TailLe α)
        (R : Pair L (EuclideanSpace ℂ D) →L[ℂ] Pair L (EuclideanSpace ℂ D))
        (_ : IsFoguelHankel (ops c) α R), True) ∧
      ∃ _ : dyadicSet m ⊆ K, True := by
  obtain ⟨c, hc⟩ := exists_car (dyadicSet 1)
  have hs := summable_of_support (dyadic_support 1)
  obtain ⟨⟨R, hR, -⟩, hsim⟩ := upper (L := ⊤) hc.isRow (fits_top (dyadic 1)) hs
  have hd : ∀ k, k ∉ dyadicSet 1 → dyadic 1 k = 0 := fun k hk => dyadic_notMem hk
  have hK : dyadicSet 1 ⊆ Finset.range (2 ^ 1) := by decide
  exact ⟨⟨_, _, _, inferInstance, ops c, hc.isRow, ⊤, dyadic 1, fits_top _, hs, R, hR, trivial⟩,
    ⟨_, _, _, inferInstance, _, c, hc, ⟨∅, 0, trivial⟩, ⊤, dyadic 1, fits_top _, hd, R, hR, _,
      hsim R hR, trivial⟩, ⟨∅, trivial⟩,
    1, _, _, _, inferInstance, _, c, hc, hK, ⊤, ENat.natCast_lt_top _,
      ⟨dyadic 1, hd, tailLe_dyadic 1, R, hR, trivial⟩, subset_rfl, trivial⟩

end FoguelHankel
