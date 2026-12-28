import DepolarizingThreshold.DecomposableNoise
import DepolarizingThreshold.DecomposableSix

/-! The fixed six-use moment at every noise level.

The moment of `not_decomposable_six` (the first block family of `DecomposableSixData`: pivots
`sixPivotFirst`, columns `sixLowerFirst`, Gram tables `sixGramFirst`) and its swap identity
`six_generating` do not depend on the noise. Its pairing with the target of `DecomposableAt p 6`
is `sixPairingAt η = B(c₁(η)) + B(c₂(η)) - 2 B(c₃(η))`, `B` the block polynomial of the first
family and `η = 1 - 4p/3`, a polynomial of degree twelve in `η`. Wherever it is negative the class
is empty at six uses (`not_decomposableAt_six_of_pairing`), hence for every `m ≥ 6` and every
smaller noise level (`not_decomposableAt_of_pairing`, by `decomposableAt_mono` and
`decomposableAt_of_le`).

The refutation law for a general triple of site vectors (`not_decomposableWith_of_blocks`) is the
law `not_decomposable_of_blocks` with the triple in place of `W_m`; it rests on the symmetric law
of the triple (`decomposableWith_symmetric`). The block polynomial is homogeneous of degree `m`
(`blockPoly_smul`), so the pairing at a rational noise level is one integer evaluation: negative at
`p = 23567/100000` (`sixPairingAt_neg`) and positive at `p = 23568/100000` (`sixPairingAt_pos`).
Hence the class is empty for every `p ≤ 23567/100000` and every `m ≥ 6`
(`not_decomposableAt_of_le_bracket`).

Tactic marks: `decide` on the block sizes, `decide +kernel` on two integer values.
-/

set_option autoImplicit false

namespace DepolarizingThreshold

open Matrix

/-- The block polynomial is homogeneous of degree `m`. -/
theorem blockPoly_smul {B n m : ℕ} (Z : Fin B → Fin n → Fin n → ℤ) (J R Q : Fin B → ℕ)
    (hm : ∀ b, 2 * J b + R b + Q b = m) (t : ℝ) (y : Fin 5 → ℝ) :
    blockPoly Z J R Q (fun c => t * y c) = t ^ m * blockPoly Z J R Q y := by
  unfold blockPoly
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  have e1 : 2 * (t * y 0 * (t * y 3) - t * y 1 * (t * y 2)) =
      t ^ 2 * (2 * (y 0 * y 3 - y 1 * y 2)) := by ring
  have e2 : 9 * (t * y 4) = t * (9 * y 4) := by ring
  have e3 : ∀ a a' : Fin n, t * y 0 + ((a' : ℕ) : ℝ) * (t * y 1) + ((a : ℕ) : ℝ) * (t * y 2) +
      ((a : ℕ) : ℝ) * ((a' : ℕ) : ℝ) * (t * y 3) =
      t * (y 0 + ((a' : ℕ) : ℝ) * y 1 + ((a : ℕ) : ℝ) * y 2 +
        ((a : ℕ) : ℝ) * ((a' : ℕ) : ℝ) * y 3) := fun a a' => by ring
  simp only [e1, e2, e3, mul_pow, mul_left_comm _ (t ^ R b), ← Finset.mul_sum]
  rw [← hm b, pow_add, pow_add, pow_mul]
  ring

/-- The symmetric law of a triple: decompositions with an invariant `Q`. -/
theorem decomposableWith_symmetric {y₁ y₂ y₃ : Fin 5 → ℝ} {m : ℕ}
    (h : DecomposableWith y₁ y₂ y₃ m) :
    ∃ P Q : (Fin m → Fin 5) → ℝ, (labelMatrix P).PosSemidef ∧ (labelMatrix Q).PosSemidef ∧
      (∀ f, (∏ i, y₁ (f i)) + (∏ i, y₂ (f i)) - 2 * ∏ i, y₃ (f i) = P f + swapImage Q f) ∧
      ∀ (σ : Equiv.Perm (Fin m)) g, Q (g ∘ σ) = Q g := by
  obtain ⟨P, Q, hP, hQ, hW⟩ := h
  have hc0 : 0 ≤ (Fintype.card (Equiv.Perm (Fin m)) : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
  have hinv : ∀ (X : (Fin m → Fin 5) → ℝ) (τ : Equiv.Perm (Fin m)) (f : Fin m → Fin 5),
      ∑ σ : Equiv.Perm (Fin m), X ((f ∘ τ) ∘ σ) = ∑ σ : Equiv.Perm (Fin m), X (f ∘ σ) := by
    intro X τ f
    exact Fintype.sum_equiv (Equiv.mulLeft τ) _ _ fun σ => by
      rw [Equiv.coe_mulLeft, Equiv.Perm.coe_mul]
      rfl
  have htarget : ∀ (σ : Equiv.Perm (Fin m)) (f : Fin m → Fin 5),
      (∏ i, y₁ ((f ∘ σ) i)) + (∏ i, y₂ ((f ∘ σ) i)) - 2 * ∏ i, y₃ ((f ∘ σ) i) =
        (∏ i, y₁ (f i)) + (∏ i, y₂ (f i)) - 2 * ∏ i, y₃ (f i) := by
    intro σ f
    simp only [Function.comp_apply]
    rw [Equiv.prod_comp σ (fun i => y₁ (f i)), Equiv.prod_comp σ (fun i => y₂ (f i)),
      Equiv.prod_comp σ (fun i => y₃ (f i))]
  refine ⟨fun f => (Fintype.card (Equiv.Perm (Fin m)) : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin m), P (f ∘ σ),
    fun g => (Fintype.card (Equiv.Perm (Fin m)) : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin m), Q (g ∘ σ),
    ?_, ?_, ?_, ?_⟩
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
        (∏ i, y₁ (f i)) + (∏ i, y₂ (f i)) - 2 * ∏ i, y₃ (f i) =
          P (f ∘ σ) + swapImage (fun g => Q (g ∘ σ)) f := by
      intro σ
      rw [swapImage_comp, ← hW (f ∘ σ), htarget]
    calc (∏ i, y₁ (f i)) + (∏ i, y₂ (f i)) - 2 * ∏ i, y₃ (f i)
        = (Fintype.card (Equiv.Perm (Fin m)) : ℝ)⁻¹ * ∑ _σ : Equiv.Perm (Fin m),
            ((∏ i, y₁ (f i)) + (∏ i, y₂ (f i)) - 2 * ∏ i, y₃ (f i)) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc, card_perm_inv_mul,
            one_mul]
      _ = (Fintype.card (Equiv.Perm (Fin m)) : ℝ)⁻¹ *
            ∑ σ : Equiv.Perm (Fin m), (P (f ∘ σ) + swapImage (fun g => Q (g ∘ σ)) f) := by
          rw [Finset.sum_congr rfl fun σ _ => hσ σ]
      _ = _ := by rw [Finset.sum_add_distrib, mul_add]
  · intro τ g
    simp only
    rw [hinv Q τ g]

/-- The refutation law of the class of a triple by two families of block vectors: exact
`L D Lᵀ` tables with nonnegative pivots, one polynomial identity between the substituted block
polynomial of the first family and the block polynomial of the second, and a negative pairing of
the first family with the target of the triple. -/
theorem not_decomposableWith_of_blocks {y₁ y₂ y₃ : Fin 5 → ℝ} {m B n : ℕ} (J R Q : Fin B → ℕ)
    (hm : ∀ b, 2 * J b + R b + Q b = m) (pivP pivQ : Fin B → Fin n → ℚ)
    (lowP lowQ : Fin B → Fin n → Fin n → ℚ) (ZP ZQ : Fin B → Fin n → Fin n → ℤ) (s : ℕ)
    (hpP : ∀ b l, 0 ≤ pivP b l) (hpQ : ∀ b l, 0 ≤ pivQ b l)
    (hZP : ∀ b a a', ∑ l, pivP b l * lowP b a l * lowP b a' l = ZP b a a')
    (hZQ : ∀ b a a', ∑ l, pivQ b l * lowQ b a l * lowQ b a' l = ZQ b a a')
    (hgen : ∀ x : Fin 5 → ℝ,
      blockPoly ZP J R Q (fun c => ∑ a, (gammaNine a c : ℝ) * x a) = s * blockPoly ZQ J R Q x)
    (hneg : blockPoly ZP J R Q y₁ + blockPoly ZP J R Q y₂ - 2 * blockPoly ZP J R Q y₃ < 0) :
    ¬ DecomposableWith y₁ y₂ y₃ m := by
  intro h
  obtain ⟨P, Q', hP, hQ, hW, hQi⟩ := decomposableWith_symmetric h
  set d : Fin B × Fin n → ℝ := fun k => (pivP k.1 k.2 : ℝ) with hd
  set v : Fin B × Fin n → (Fin m → Fin 3) → ℝ := blockFamily J R Q lowP with hv
  have hgenP : ∀ y : Fin 5 → ℝ, ∑ f, squareMoment d v f * ∏ i, y (f i) = blockPoly ZP J R Q y :=
    blockFamily_generating J R Q hm pivP lowP ZP hZP
  have hgenQ : ∀ y : Fin 5 → ℝ, ∑ g, squareMoment (fun k : Fin B × Fin n => (pivQ k.1 k.2 : ℝ))
      (blockFamily (m := m) J R Q lowQ) g * ∏ i, y (g i) = blockPoly ZQ J R Q y :=
    blockFamily_generating J R Q hm pivQ lowQ ZQ hZQ
  have hscale : ∀ g : Fin m → Fin 5,
      squareMoment (fun k : Fin B × Fin n => (s : ℝ) * (pivQ k.1 k.2 : ℝ))
        (blockFamily J R Q lowQ) g =
        s * squareMoment (fun k : Fin B × Fin n => (pivQ k.1 k.2 : ℝ))
          (blockFamily J R Q lowQ) g := by
    intro g
    simp only [squareMoment, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  have hsw : ∀ g : Fin m → Fin 5,
      ∑ σ : Equiv.Perm (Fin m), swapMoment (squareMoment d v) (g ∘ σ) =
        ∑ σ : Equiv.Perm (Fin m), squareMoment
          (fun k : Fin B × Fin n => (s : ℝ) * (pivQ k.1 k.2 : ℝ)) (blockFamily J R Q lowQ)
          (g ∘ σ) := by
    refine sum_perm_eq_of_eval_eq _ _ fun x => ?_
    rw [swapMoment_generating]
    have h1 := hgenP (fun c => ∑ a, (gammaNine a c : ℝ) * x a)
    have h2 := hgenQ x
    simp only [hscale, mul_assoc, ← Finset.mul_sum]
    rw [h1, h2]
    exact hgen x
  have hQsw : ∑ g, Q' g * swapMoment (squareMoment d v) g =
      ∑ g, Q' g * squareMoment (fun k : Fin B × Fin n => (s : ℝ) * (pivQ k.1 k.2 : ℝ))
        (blockFamily J R Q lowQ) g := by
    rw [sum_mul_eq_of_invariant Q' (swapMoment (squareMoment d v)) hQi,
      sum_mul_eq_of_invariant Q'
        (squareMoment (fun k : Fin B × Fin n => (s : ℝ) * (pivQ k.1 k.2 : ℝ))
          (blockFamily J R Q lowQ)) hQi]
    simp only [hsw]
  have hsplit : ∑ f, squareMoment d v f *
      ((∏ i, y₁ (f i)) + (∏ i, y₂ (f i)) - 2 * ∏ i, y₃ (f i)) =
      ∑ f, squareMoment d v f * P f + ∑ g, Q' g * swapMoment (squareMoment d v) g := by
    have e1 : ∀ f, squareMoment d v f *
        ((∏ i, y₁ (f i)) + (∏ i, y₂ (f i)) - 2 * ∏ i, y₃ (f i)) =
        squareMoment d v f * P f + squareMoment d v f * swapImage Q' f := fun f => by
      rw [hW f, mul_add]
    rw [Finset.sum_congr rfl fun f _ => e1 f, Finset.sum_add_distrib]
    congr 1
    simp only [swapImage, swapMoment, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun f _ => by ring
  have hval : ∑ f, squareMoment d v f *
      ((∏ i, y₁ (f i)) + (∏ i, y₂ (f i)) - 2 * ∏ i, y₃ (f i)) =
      blockPoly ZP J R Q y₁ + blockPoly ZP J R Q y₂ - 2 * blockPoly ZP J R Q y₃ := by
    have e2 : ∀ f, squareMoment d v f *
        ((∏ i, y₁ (f i)) + (∏ i, y₂ (f i)) - 2 * ∏ i, y₃ (f i)) =
        squareMoment d v f * ∏ i, y₁ (f i) + squareMoment d v f * ∏ i, y₂ (f i) -
          2 * (squareMoment d v f * ∏ i, y₃ (f i)) := fun f => by ring
    rw [Finset.sum_congr rfl fun f _ => e2 f, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, hgenP, hgenP, hgenP]
  have h3 := squareMoment_pairing_nonneg d v
    (fun k => by simp only [hd]; exact_mod_cast hpP k.1 k.2) P hP
  have h4 : 0 ≤ ∑ g, Q' g * squareMoment (fun k : Fin B × Fin n => (s : ℝ) * (pivQ k.1 k.2 : ℝ))
      (blockFamily J R Q lowQ) g := by
    have := squareMoment_pairing_nonneg (fun k : Fin B × Fin n => (s : ℝ) * (pivQ k.1 k.2 : ℝ))
      (blockFamily J R Q lowQ)
      (fun k => mul_nonneg (Nat.cast_nonneg s) (by exact_mod_cast hpQ k.1 k.2)) Q' hQ
    simpa only [mul_comm] using this
  linarith

/-- The pairing of the six-use moment with the target of the class at `η = 1 - 4p/3`. -/
noncomputable def sixPairingAt (η : ℝ) : ℝ :=
  blockPoly sixGramFirst sixSinglets sixNodes sixProjectors (siteVecOne η) +
    blockPoly sixGramFirst sixSinglets sixNodes sixProjectors (siteVecTwo η) -
      2 * blockPoly sixGramFirst sixSinglets sixNodes sixProjectors (siteVecThree η)

/-- Where the pairing is negative the class is empty at six uses. -/
theorem not_decomposableAt_six_of_pairing {p : ℝ} (h : sixPairingAt (1 - 4 * p / 3) < 0) :
    ¬ DecomposableAt p 6 :=
  not_decomposableWith_of_blocks sixSinglets sixNodes sixProjectors (by decide) sixPivotFirst
    sixPivotSecond sixLowerFirst sixLowerSecond sixGramFirst sixGramSecond 531441
    sixPivotFirst_nonneg sixPivotSecond_nonneg sixFirst_ldl sixSecond_ldl six_generating h

/-- A negative pairing at `p₀ ≤ 3/4` empties the class for every `p ≤ p₀` and every `m ≥ 6`. -/
theorem not_decomposableAt_of_pairing {p₀ p : ℝ} (h : sixPairingAt (1 - 4 * p₀ / 3) < 0)
    (hp₀ : p₀ ≤ 3 / 4) (hp : p ≤ p₀) {m : ℕ} (hm : 6 ≤ m) : ¬ DecomposableAt p m := fun hD =>
  not_decomposableAt_six_of_pairing h (decomposableAt_of_le hm (decomposableAt_mono hp hp₀ hD))

/-- The pairing at `p = 23567/100000` is negative (one integer evaluation). -/
theorem sixPairingAt_neg : sixPairingAt (1 - 4 * (23567 / 100000) / 3) < 0 := by
  have h6 : ∀ b, 2 * sixSinglets b + sixNodes b + sixProjectors b = 6 := by decide
  have hS : (150000 : ℤ) ^ 6 *
      (blockPolyInt sixGramFirst sixSinglets sixNodes sixProjectors
          ![1067196, -70701, -70701, 141402, 23567] +
        blockPolyInt sixGramFirst sixSinglets sixNodes sixProjectors
          ![-167196, 546495, 546495, -167196, 126433]) -
      2 * blockPolyInt sixGramFirst sixSinglets sixNodes sixProjectors
          ![95232725604, 21818187198, 21818187198, 4998631401, 0] < 0 := by
    decide +kernel
  have e1 : siteVecOne (1 - 4 * (23567 / 100000) / 3) = fun c => (150000 : ℝ)⁻¹ *
      (((![1067196, -70701, -70701, 141402, 23567] : Fin 5 → ℤ) c : ℤ) : ℝ) := by
    funext c
    fin_cases c <;> simp [siteVecOne] <;> norm_num
  have e2 : siteVecTwo (1 - 4 * (23567 / 100000) / 3) = fun c => (150000 : ℝ)⁻¹ *
      (((![-167196, 546495, 546495, -167196, 126433] : Fin 5 → ℤ) c : ℤ) : ℝ) := by
    funext c
    fin_cases c <;> simp [siteVecTwo] <;> norm_num
  have e3 : siteVecThree (1 - 4 * (23567 / 100000) / 3) = fun c => ((150000 : ℝ) ^ 2)⁻¹ *
      (((![95232725604, 21818187198, 21818187198, 4998631401, 0] : Fin 5 → ℤ) c : ℤ) : ℝ) := by
    funext c
    fin_cases c <;> simp [siteVecThree] <;> norm_num
  rw [sixPairingAt, e1, e2, e3, blockPoly_smul _ _ _ _ h6, blockPoly_smul _ _ _ _ h6,
    blockPoly_smul _ _ _ _ h6, blockPoly_intCast, blockPoly_intCast, blockPoly_intCast]
  generalize blockPolyInt sixGramFirst sixSinglets sixNodes sixProjectors
    ![1067196, -70701, -70701, 141402, 23567] = B₁ at hS ⊢
  generalize blockPolyInt sixGramFirst sixSinglets sixNodes sixProjectors
    ![-167196, 546495, 546495, -167196, 126433] = B₂ at hS ⊢
  generalize blockPolyInt sixGramFirst sixSinglets sixNodes sixProjectors
    ![95232725604, 21818187198, 21818187198, 4998631401, 0] = B₃ at hS ⊢
  have hR : (150000 : ℝ) ^ 6 * ((B₁ : ℝ) + B₂) - 2 * B₃ < 0 := by exact_mod_cast hS
  have key : (150000 : ℝ)⁻¹ ^ 6 * (B₁ : ℝ) + (150000 : ℝ)⁻¹ ^ 6 * (B₂ : ℝ) -
      2 * (((150000 : ℝ) ^ 2)⁻¹ ^ 6 * (B₃ : ℝ)) =
      ((150000 : ℝ) ^ 12)⁻¹ * ((150000 : ℝ) ^ 6 * ((B₁ : ℝ) + B₂) - 2 * B₃) := by ring
  rw [key]
  exact mul_neg_of_pos_of_neg (by positivity) hR

/-- The pairing at `p = 23568/100000` is positive (one integer evaluation): the fixed moment
separates nothing there. -/
theorem sixPairingAt_pos : 0 < sixPairingAt (1 - 4 * (23568 / 100000) / 3) := by
  have h6 : ∀ b, 2 * sixSinglets b + sixNodes b + sixProjectors b = 6 := by decide
  have hS : 0 < (6250 : ℤ) ^ 6 *
      (blockPolyInt sixGramFirst sixSinglets sixNodes sixProjectors
          ![44466, -2946, -2946, 5892, 982] +
        blockPolyInt sixGramFirst sixSinglets sixNodes sixProjectors
          ![-6966, 22770, 22770, -6966, 5268]) -
      2 * blockPolyInt sixGramFirst sixSinglets sixNodes sixProjectors
          ![165328164, 37879668, 37879668, 8678916, 0] := by
    decide +kernel
  have e1 : siteVecOne (1 - 4 * (23568 / 100000) / 3) = fun c => (6250 : ℝ)⁻¹ *
      (((![44466, -2946, -2946, 5892, 982] : Fin 5 → ℤ) c : ℤ) : ℝ) := by
    funext c
    fin_cases c <;> simp [siteVecOne] <;> norm_num
  have e2 : siteVecTwo (1 - 4 * (23568 / 100000) / 3) = fun c => (6250 : ℝ)⁻¹ *
      (((![-6966, 22770, 22770, -6966, 5268] : Fin 5 → ℤ) c : ℤ) : ℝ) := by
    funext c
    fin_cases c <;> simp [siteVecTwo] <;> norm_num
  have e3 : siteVecThree (1 - 4 * (23568 / 100000) / 3) = fun c => ((6250 : ℝ) ^ 2)⁻¹ *
      (((![165328164, 37879668, 37879668, 8678916, 0] : Fin 5 → ℤ) c : ℤ) : ℝ) := by
    funext c
    fin_cases c <;> simp [siteVecThree] <;> norm_num
  rw [sixPairingAt, e1, e2, e3, blockPoly_smul _ _ _ _ h6, blockPoly_smul _ _ _ _ h6,
    blockPoly_smul _ _ _ _ h6, blockPoly_intCast, blockPoly_intCast, blockPoly_intCast]
  generalize blockPolyInt sixGramFirst sixSinglets sixNodes sixProjectors
    ![44466, -2946, -2946, 5892, 982] = B₁ at hS ⊢
  generalize blockPolyInt sixGramFirst sixSinglets sixNodes sixProjectors
    ![-6966, 22770, 22770, -6966, 5268] = B₂ at hS ⊢
  generalize blockPolyInt sixGramFirst sixSinglets sixNodes sixProjectors
    ![165328164, 37879668, 37879668, 8678916, 0] = B₃ at hS ⊢
  have hR : 0 < (6250 : ℝ) ^ 6 * ((B₁ : ℝ) + B₂) - 2 * B₃ := by exact_mod_cast hS
  have key : (6250 : ℝ)⁻¹ ^ 6 * (B₁ : ℝ) + (6250 : ℝ)⁻¹ ^ 6 * (B₂ : ℝ) -
      2 * (((6250 : ℝ) ^ 2)⁻¹ ^ 6 * (B₃ : ℝ)) =
      ((6250 : ℝ) ^ 12)⁻¹ * ((6250 : ℝ) ^ 6 * ((B₁ : ℝ) + B₂) - 2 * B₃) := by ring
  rw [key]
  exact mul_pos (by positivity) hR

/-- The decomposable class is empty for every `p ≤ 23567/100000` and every `m ≥ 6`. -/
theorem not_decomposableAt_of_le_bracket {p : ℝ} (hp : p ≤ 23567 / 100000) {m : ℕ}
    (hm : 6 ≤ m) : ¬ DecomposableAt p m :=
  not_decomposableAt_of_pairing sixPairingAt_neg (by norm_num) hp hm

end DepolarizingThreshold
