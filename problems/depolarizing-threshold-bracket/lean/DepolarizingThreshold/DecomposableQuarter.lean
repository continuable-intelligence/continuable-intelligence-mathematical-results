import DepolarizingThreshold.DecomposableHalf
import DepolarizingThreshold.DecomposableSixNoise

/-! The decomposable class at the noise level `p = 1/4` for every number of uses.

At `p = 1/4` (`η = 2/3`) the site vectors are signed sums of three label squares. On the side
`x ⊗ conj L`, with `u = (2/3, 1/6, 0)`, `v = (1, -1/2, 0)`, `t = (0, 0, 1)` (`quarterVec`), weights
`ω = (9, 3, 1/6)` (`quarterWeight`) and signs `σ = (1, -1, 1)` (`quarterSign`):
`c₁ = Σ ω_k v_k v_kᵀ` (`siteVecOne_quarter`), `c₃ = 9 u uᵀ` (`siteVecThree_quarter`) and the
cross vector `y = Σ σ_k ω_k v_k v_kᵀ`. On the side `x ⊗ L`, with `z = (1, 1/4, 0)`, `v`, `t`
(`quarterSwapVec`) and weights `ρ = (4/9, 1/3, 1/54)` (`quarterSwapWeight`), the vector
`k = Σ ρ_l z_l z_lᵀ` has swap image `c₂` (`swap_quarter_one`) and the signed vector
`y' = Σ σ_l ρ_l z_l z_lᵀ` has swap image `y` (`swap_quarter_signed`).

A product of signed sums of label squares over the sites expands over the label strings
(`prod_sum_signed`). Hence `∏ c₁ + ∏ y - 2 ∏ c₃` is the sum over the strings `κ ≠ 0` of the
label squares with weights `(∏ ω)(1 + ∏ σ)` (`prod_add_signed_sub_squares`), and `∏ k - ∏ y'`
the sum of the label squares with weights `(∏ ρ)(1 - ∏ σ)` (`prod_sub_signed_squares`); both
weights are nonnegative since `|∏ σ| ≤ 1` (`abs_prod_sign_le`). With `P = ∏ c₁ + ∏ y - 2 ∏ c₃` and
`Q = ∏ k - ∏ y'` the target is `P + Γ^{⊗m} Q`, the cross products `∏ y` cancel: the class holds at
`p = 1/4` for every `m` (`decomposableAt_quarter`), on `[1/4, 3/4]` by the up-set law
(`decomposableAt_of_quarter_le`), and for `m ≥ 6` the opening point of the class lies in
`(23567/100000, 1/4]` (`decomposableAt_bracket`).

This is the label form of the certificate of a symmetric two-extension: `P` is the Gram form of a
sum of two tensor products with the common square `c₃` removed, `Q` the Gram form of a
difference of two tensor products on the side `x ⊗ L`.

Tactic marks: `fin_cases` on the fixed site tables (five entries per vector); no `decide`.
-/

set_option autoImplicit false

namespace DepolarizingThreshold

open Matrix

/-- The label vectors of the side `x ⊗ conj L` at `η = 2/3`: `u`, `v`, `t`. -/
noncomputable def quarterVec : Fin 3 → Fin 3 → ℝ :=
  ![![2 / 3, 1 / 6, 0], ![1, -1 / 2, 0], ![0, 0, 1]]

/-- The weights of the first site vector at `η = 2/3`. -/
noncomputable def quarterWeight : Fin 3 → ℝ := ![9, 3, 1 / 6]

/-- The signs of the cross vectors. -/
noncomputable def quarterSign : Fin 3 → ℝ := ![1, -1, 1]

/-- The label vectors of the side `x ⊗ L` at `η = 2/3`: `z`, `v`, `t`. -/
noncomputable def quarterSwapVec : Fin 3 → Fin 3 → ℝ :=
  ![![1, 1 / 4, 0], ![1, -1 / 2, 0], ![0, 0, 1]]

/-- The weights of the side `x ⊗ L` at `η = 2/3`. -/
noncomputable def quarterSwapWeight : Fin 3 → ℝ := ![4 / 9, 1 / 3, 1 / 54]

/-- A signed sum of site label squares. -/
noncomputable def signedSquares (σ ω : Fin 3 → ℝ) (V : Fin 3 → Fin 3 → ℝ) (d : Fin 5) : ℝ :=
  ∑ k, σ k * ω k * (V k (pairOne d) * V k (pairTwo d))

theorem quarterWeight_nonneg (k : Fin 3) : 0 ≤ quarterWeight k := by
  fin_cases k <;> norm_num [quarterWeight]

theorem quarterSwapWeight_nonneg (k : Fin 3) : 0 ≤ quarterSwapWeight k := by
  fin_cases k <;> norm_num [quarterSwapWeight]

theorem quarterSign_abs (k : Fin 3) : |quarterSign k| ≤ 1 := by
  fin_cases k <;> norm_num [quarterSign]

theorem quarterSign_zero : quarterSign 0 = 1 := by
  simp [quarterSign]

/-- A product of signs of absolute value at most one has absolute value at most one. -/
theorem abs_prod_sign_le {m : ℕ} {σ : Fin 3 → ℝ} (hσ : ∀ k, |σ k| ≤ 1) (κ : Fin m → Fin 3) :
    |∏ i, σ (κ i)| ≤ 1 := by
  rw [Finset.abs_prod]
  exact Finset.prod_le_one (fun i _ => abs_nonneg _) fun i _ => hσ (κ i)

/-- The product over the sites of signed sums of label squares, expanded over label strings. -/
theorem prod_sum_signed {m : ℕ} (σ ω : Fin 3 → ℝ) (V : Fin 3 → Fin 3 → ℝ) (f : Fin m → Fin 5) :
    ∏ i, signedSquares σ ω V (f i) = ∑ κ : Fin m → Fin 3,
      (∏ i, ω (κ i)) * (∏ i, σ (κ i)) * (∏ i, V (κ i) (pairOne (f i))) *
        ∏ i, V (κ i) (pairTwo (f i)) := by
  unfold signedSquares
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun κ _ => ?_
  simp only [Finset.prod_mul_distrib]
  ring

/-- The sum of the plain and the signed products minus twice the product of the first square is a
sum of label squares over the strings other than the constant one. -/
theorem prod_add_signed_sub_squares {m : ℕ} {σ ω : Fin 3 → ℝ} (V : Fin 3 → Fin 3 → ℝ)
    (hσ : σ 0 = 1) (f : Fin m → Fin 5) :
    (∏ i, signedSquares (fun _ => 1) ω V (f i)) + (∏ i, signedSquares σ ω V (f i)) -
        2 * ∏ i, ω 0 * (V 0 (pairOne (f i)) * V 0 (pairTwo (f i))) =
      ∑ κ : Fin m → Fin 3, (if κ = (fun _ => 0) then 0 else
        (∏ i, ω (κ i)) * (1 + ∏ i, σ (κ i))) *
          (∏ i, V (κ i) (pairOne (f i))) * ∏ i, V (κ i) (pairTwo (f i)) := by
  have h0 : 2 * ∏ i, ω 0 * (V 0 (pairOne (f i)) * V 0 (pairTwo (f i))) =
      ∑ κ : Fin m → Fin 3, if κ = (fun _ => 0) then
        (∏ i, ω (κ i)) * (1 + ∏ i, σ (κ i)) * (∏ i, V (κ i) (pairOne (f i))) *
          ∏ i, V (κ i) (pairTwo (f i)) else 0 := by
    rw [Finset.sum_ite_eq']
    simp only [Finset.mem_univ, if_true, hσ, Finset.prod_const_one, Finset.prod_mul_distrib]
    ring
  rw [prod_sum_signed, prod_sum_signed, h0, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun κ _ => ?_
  simp only [Finset.prod_const_one]
  split_ifs <;> ring

/-- The plain product minus the signed product is a sum of label squares. -/
theorem prod_sub_signed_squares {m : ℕ} (σ ρ : Fin 3 → ℝ) (Z : Fin 3 → Fin 3 → ℝ)
    (g : Fin m → Fin 5) :
    (∏ i, signedSquares (fun _ => 1) ρ Z (g i)) - ∏ i, signedSquares σ ρ Z (g i) =
      ∑ κ : Fin m → Fin 3, (∏ i, ρ (κ i)) * (1 - ∏ i, σ (κ i)) *
        (∏ i, Z (κ i) (pairOne (g i))) * ∏ i, Z (κ i) (pairTwo (g i)) := by
  rw [prod_sum_signed, prod_sum_signed, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun κ _ => ?_
  simp only [Finset.prod_const_one]
  ring

/-- The swap image of a product over the sites is the product of the site swap images. -/
theorem swapImage_prod {m : ℕ} (a : Fin 5 → ℝ) (f : Fin m → Fin 5) :
    swapImage (fun g => ∏ i, a (g i)) f = ∏ i, ∑ c, a c * (gammaNine c (f i) : ℝ) := by
  rw [Fintype.prod_sum (fun i c => a c * (gammaNine c (f i) : ℝ))]
  unfold swapImage
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [← Finset.prod_mul_distrib]

theorem swapImage_sub {m : ℕ} (A B : (Fin m → Fin 5) → ℝ) (f : Fin m → Fin 5) :
    swapImage (fun g => A g - B g) f = swapImage A f - swapImage B f := by
  simp only [swapImage, sub_mul, Finset.sum_sub_distrib]

theorem siteVecOne_quarter (d : Fin 5) :
    siteVecOne (1 - 4 * (1 / 4) / 3) d = signedSquares (fun _ => 1) quarterWeight quarterVec d := by
  fin_cases d <;>
    simp [siteVecOne, signedSquares, quarterWeight, quarterVec, pairOne, pairTwo,
      Fin.sum_univ_three] <;> norm_num

theorem siteVecThree_quarter (d : Fin 5) :
    siteVecThree (1 - 4 * (1 / 4) / 3) d =
      quarterWeight 0 * (quarterVec 0 (pairOne d) * quarterVec 0 (pairTwo d)) := by
  fin_cases d <;> simp [siteVecThree, quarterWeight, quarterVec, pairOne, pairTwo] <;> norm_num

/-- The swap image of `k` is the second site vector at `η = 2/3`. -/
theorem swap_quarter_one (d : Fin 5) :
    ∑ c, signedSquares (fun _ => 1) quarterSwapWeight quarterSwapVec c * (gammaNine c d : ℝ) =
      siteVecTwo (1 - 4 * (1 / 4) / 3) d := by
  fin_cases d <;>
    simp [signedSquares, quarterSwapWeight, quarterSwapVec, siteVecTwo, gammaNine, pairOne,
      pairTwo, Fin.sum_univ_five, Fin.sum_univ_three] <;> norm_num

/-- The swap image of `y'` is the cross vector `y`. -/
theorem swap_quarter_signed (d : Fin 5) :
    ∑ c, signedSquares quarterSign quarterSwapWeight quarterSwapVec c * (gammaNine c d : ℝ) =
      signedSquares quarterSign quarterWeight quarterVec d := by
  fin_cases d <;>
    simp [signedSquares, quarterSign, quarterSwapWeight, quarterSwapVec, quarterWeight,
      quarterVec, gammaNine, pairOne, pairTwo, Fin.sum_univ_five, Fin.sum_univ_three] <;> norm_num

/-- The decomposable class holds at `p = 1/4` for every number of uses. -/
theorem decomposableAt_quarter (m : ℕ) : DecomposableAt (1 / 4) m := by
  unfold DecomposableAt DecomposableWith
  refine ⟨fun f => (∏ i, signedSquares (fun _ => 1) quarterWeight quarterVec (f i)) +
      (∏ i, signedSquares quarterSign quarterWeight quarterVec (f i)) -
      2 * ∏ i, quarterWeight 0 * (quarterVec 0 (pairOne (f i)) * quarterVec 0 (pairTwo (f i))),
    fun g => (∏ i, signedSquares (fun _ => 1) quarterSwapWeight quarterSwapVec (g i)) -
      ∏ i, signedSquares quarterSign quarterSwapWeight quarterSwapVec (g i), ?_, ?_, fun f => ?_⟩
  · convert posSemidef_labelMatrix_of_squares
      (fun κ : Fin m → Fin 3 => if κ = (fun _ => 0) then 0 else
        (∏ i, quarterWeight (κ i)) * (1 + ∏ i, quarterSign (κ i)))
      (fun κ ι => ∏ i, quarterVec (κ i) (ι i)) (fun κ => by
        split_ifs
        · exact le_refl 0
        · exact mul_nonneg (Finset.prod_nonneg fun i _ => quarterWeight_nonneg (κ i))
            (by linarith [(abs_le.mp (abs_prod_sign_le quarterSign_abs κ)).1])) using 2
    funext f
    exact prod_add_signed_sub_squares quarterVec quarterSign_zero f
  · convert posSemidef_labelMatrix_of_squares
      (fun κ : Fin m → Fin 3 => (∏ i, quarterSwapWeight (κ i)) * (1 - ∏ i, quarterSign (κ i)))
      (fun κ ι => ∏ i, quarterSwapVec (κ i) (ι i)) (fun κ =>
        mul_nonneg (Finset.prod_nonneg fun i _ => quarterSwapWeight_nonneg (κ i))
          (by linarith [(abs_le.mp (abs_prod_sign_le quarterSign_abs κ)).2])) using 2
    funext g
    exact prod_sub_signed_squares quarterSign quarterSwapWeight quarterSwapVec g
  · have h1 : ∏ i, siteVecOne (1 - 4 * (1 / 4) / 3) (f i) =
        ∏ i, signedSquares (fun _ => 1) quarterWeight quarterVec (f i) :=
      Finset.prod_congr rfl fun i _ => siteVecOne_quarter (f i)
    have h3 : ∏ i, siteVecThree (1 - 4 * (1 / 4) / 3) (f i) =
        ∏ i, quarterWeight 0 * (quarterVec 0 (pairOne (f i)) * quarterVec 0 (pairTwo (f i))) :=
      Finset.prod_congr rfl fun i _ => siteVecThree_quarter (f i)
    have h2 : swapImage (fun g : Fin m → Fin 5 =>
        (∏ i, signedSquares (fun _ => 1) quarterSwapWeight quarterSwapVec (g i)) -
          ∏ i, signedSquares quarterSign quarterSwapWeight quarterSwapVec (g i)) f =
        (∏ i, siteVecTwo (1 - 4 * (1 / 4) / 3) (f i)) -
          ∏ i, signedSquares quarterSign quarterWeight quarterVec (f i) := by
      rw [swapImage_sub, swapImage_prod, swapImage_prod]
      simp only [swap_quarter_one, swap_quarter_signed]
    beta_reduce
    rw [h1, h3, h2]
    ring

/-- The decomposable class holds on `[1/4, 3/4]` for every number of uses. -/
theorem decomposableAt_of_quarter_le {p : ℝ} (hp : 1 / 4 ≤ p) (hp' : p ≤ 3 / 4) (m : ℕ) :
    DecomposableAt p m :=
  decomposableAt_mono hp hp' (decomposableAt_quarter m)

/-- For `m ≥ 6` the class is empty at `p = 23567/100000` and nonempty at `p = 1/4`. -/
theorem decomposableAt_bracket {m : ℕ} (hm : 6 ≤ m) :
    ¬ DecomposableAt (23567 / 100000) m ∧ DecomposableAt (1 / 4) m :=
  ⟨not_decomposableAt_of_le_bracket le_rfl hm, decomposableAt_quarter m⟩

end DepolarizingThreshold
