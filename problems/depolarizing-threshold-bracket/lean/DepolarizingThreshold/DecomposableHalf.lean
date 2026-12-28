import DepolarizingThreshold.DecomposableNoise

/-! The decomposable class at the noise level `p = 1/2` for every number of uses.

At `p = 1/2` (`η = 1/3`) the three site vectors are sums of label squares with one common
first square: `c₃ = 9 v₀ v₀ᵀ`, `c₁ = 9 v₀ v₀ᵀ + v₁ v₁ᵀ + (1/3) t tᵀ` and
`c₂ = 9 v₀ v₀ᵀ + (2/3) t tᵀ`, with `v₀ = (1/3, 1/3, 0)`, `v₁ = (2, -1, 0)`, `t = (0, 0, 1)`
(`halfVec`, `halfWeightOne`, `halfWeightTwo`). So `∏ c₁ + ∏ c₂ - 2 ∏ c₃` is the sum of
`∏ c₁ - ∏ c₃` and `∏ c₂ - ∏ c₃`, each a sum of label squares with nonnegative weights over the
strings other than the constant one (`prod_sub_prod_squares`): the decomposition holds with
`Q = 0` for every `m` (`decomposableAt_half`), and by the up-set law on all of `[1/2, 3/4]`
(`decomposableAt_of_half_le`).

Tactic marks: `fin_cases` on the fixed site tables (five entries per vector); no `decide`.
-/

set_option autoImplicit false

namespace DepolarizingThreshold

open Matrix

/-- The label vectors of the site squares at `η = 1/3`. -/
noncomputable def halfVec : Fin 3 → Fin 3 → ℝ :=
  ![![1 / 3, 1 / 3, 0], ![2, -1, 0], ![0, 0, 1]]

/-- The weights of the first site vector at `η = 1/3`. -/
noncomputable def halfWeightOne : Fin 3 → ℝ := ![9, 1, 1 / 3]

/-- The weights of the second site vector at `η = 1/3`. -/
noncomputable def halfWeightTwo : Fin 3 → ℝ := ![9, 0, 2 / 3]

theorem halfWeightOne_nonneg (k : Fin 3) : 0 ≤ halfWeightOne k := by
  fin_cases k <;> norm_num [halfWeightOne]

theorem halfWeightTwo_nonneg (k : Fin 3) : 0 ≤ halfWeightTwo k := by
  fin_cases k <;> norm_num [halfWeightTwo]

theorem siteVecOne_half (d : Fin 5) :
    siteVecOne (1 - 4 * (1 / 2) / 3) d =
      ∑ k, halfWeightOne k * (halfVec k (pairOne d) * halfVec k (pairTwo d)) := by
  fin_cases d <;>
    simp [siteVecOne, halfWeightOne, halfVec, pairOne, pairTwo, Fin.sum_univ_three] <;> norm_num

theorem siteVecTwo_half (d : Fin 5) :
    siteVecTwo (1 - 4 * (1 / 2) / 3) d =
      ∑ k, halfWeightTwo k * (halfVec k (pairOne d) * halfVec k (pairTwo d)) := by
  fin_cases d <;>
    simp [siteVecTwo, halfWeightTwo, halfVec, pairOne, pairTwo, Fin.sum_univ_three] <;> norm_num

theorem siteVecThree_half (d : Fin 5) :
    siteVecThree (1 - 4 * (1 / 2) / 3) d = 9 * (halfVec 0 (pairOne d) * halfVec 0 (pairTwo d)) := by
  fin_cases d <;> simp [siteVecThree, halfVec, pairOne, pairTwo] <;> norm_num

/-- The weighted label squares of `2 (∏ Σₖ ωₖ vₖ vₖᵀ - ∏ ω₀ v₀ v₀ᵀ)` at `η = 1/3`. -/
noncomputable def halfSquares {m : ℕ} (ω : Fin 3 → ℝ) (f : Fin m → Fin 5) : ℝ :=
  ∑ κ : Fin m → Fin 3, (2 * if κ = (fun _ => 0) then 0 else ∏ i, ω (κ i)) *
    (∏ i, halfVec (κ i) (pairOne (f i))) * ∏ i, halfVec (κ i) (pairTwo (f i))

theorem posSemidef_halfSquares {m : ℕ} {ω : Fin 3 → ℝ} (hω : ∀ k, 0 ≤ ω k) :
    (labelMatrix (halfSquares (m := m) ω)).PosSemidef := by
  have h := posSemidef_labelMatrix_of_squares
    (fun κ : Fin m → Fin 3 => 2 * if κ = (fun _ => 0) then 0 else ∏ i, ω (κ i))
    (fun κ ι => ∏ i, halfVec (κ i) (ι i)) fun κ => by
      split_ifs
      · simp
      · exact mul_nonneg (by norm_num) (Finset.prod_nonneg fun i _ => hω (κ i))
  exact h

theorem labelMatrix_zero {m : ℕ} : labelMatrix (fun _ : Fin m → Fin 5 => (0 : ℝ)) = 0 := by
  ext ι ι'
  simp [labelMatrix]

/-- The decomposable class holds at `p = 1/2` for every number of uses, with `Q = 0`. -/
theorem decomposableAt_half (m : ℕ) : DecomposableAt (1 / 2) m := by
  unfold DecomposableAt
  refine ⟨fun f => 1 / 2 * halfSquares halfWeightOne f + 1 / 2 * halfSquares halfWeightTwo f,
    fun _ => 0, ?_, ?_, fun f => ?_⟩
  · rw [labelMatrix_add, labelMatrix_mul, labelMatrix_mul]
    exact ((posSemidef_halfSquares halfWeightOne_nonneg).smul (by norm_num)).add
      ((posSemidef_halfSquares halfWeightTwo_nonneg).smul (by norm_num))
  · rw [labelMatrix_zero]
    exact PosSemidef.zero
  · have e1 : 2 * ((∏ i, ∑ k, halfWeightOne k *
        (halfVec k (pairOne (f i)) * halfVec k (pairTwo (f i)))) -
        ∏ i, halfWeightOne 0 * (halfVec 0 (pairOne (f i)) * halfVec 0 (pairTwo (f i)))) =
        halfSquares halfWeightOne f := prod_sub_prod_squares halfWeightOne halfVec f
    have e2 : 2 * ((∏ i, ∑ k, halfWeightTwo k *
        (halfVec k (pairOne (f i)) * halfVec k (pairTwo (f i)))) -
        ∏ i, halfWeightTwo 0 * (halfVec 0 (pairOne (f i)) * halfVec 0 (pairTwo (f i)))) =
        halfSquares halfWeightTwo f := prod_sub_prod_squares halfWeightTwo halfVec f
    have w1 : halfWeightOne 0 = 9 := by simp [halfWeightOne]
    have w2 : halfWeightTwo 0 = 9 := by simp [halfWeightTwo]
    rw [w1] at e1
    rw [w2] at e2
    have h1 : ∏ i, siteVecOne (1 - 4 * (1 / 2) / 3) (f i) = ∏ i, ∑ k, halfWeightOne k *
        (halfVec k (pairOne (f i)) * halfVec k (pairTwo (f i))) :=
      Finset.prod_congr rfl fun i _ => siteVecOne_half (f i)
    have h2 : ∏ i, siteVecTwo (1 - 4 * (1 / 2) / 3) (f i) = ∏ i, ∑ k, halfWeightTwo k *
        (halfVec k (pairOne (f i)) * halfVec k (pairTwo (f i))) :=
      Finset.prod_congr rfl fun i _ => siteVecTwo_half (f i)
    have h3 : ∏ i, siteVecThree (1 - 4 * (1 / 2) / 3) (f i) =
        ∏ i, 9 * (halfVec 0 (pairOne (f i)) * halfVec 0 (pairTwo (f i))) :=
      Finset.prod_congr rfl fun i _ => siteVecThree_half (f i)
    have hs : swapImage (fun _ : Fin m → Fin 5 => (0 : ℝ)) f = 0 := by simp [swapImage]
    rw [hs, h1, h2, h3]
    linarith

/-- The decomposable class holds on `[1/2, 3/4]` for every number of uses. -/
theorem decomposableAt_of_half_le {p : ℝ} (hp : 1 / 2 ≤ p) (hp' : p ≤ 3 / 4) (m : ℕ) :
    DecomposableAt p m :=
  decomposableAt_mono hp hp' (decomposableAt_half m)

end DepolarizingThreshold
