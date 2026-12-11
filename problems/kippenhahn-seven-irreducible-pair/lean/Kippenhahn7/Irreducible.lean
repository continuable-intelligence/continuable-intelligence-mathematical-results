import Kippenhahn7.Witness

/-!
# The pair `W7` is irreducible

Let `p = e₃ + e₅`, the eigenvector of `wA₁` for its simple eigenvalue `2`.

* `wA₁_spectral`: `wA₁⁴ x + 2 wA₁³ x − 2 wA₁² x − 4 wA₁ x = 8 (x₃ + x₅) p` for every `x`
  (the spectral projection of `wA₁` onto `ℂ p`, scaled by `16`).
* `eq_top_of_pv_mem`: every subspace invariant under `wA₁, wA₂` that contains `p` is `ℂ⁷`
  (the explicit vectors `wA₂ p`, `wA₂² p`, `wA₂³ p`, … give the seven basis vectors).
* `mulVec_mem_dotAnn`: for symmetric matrices the annihilator of an invariant subspace under the
  bilinear dot product is invariant.

If an invariant `V` has a vector with `x₃ + x₅ ≠ 0`, then `p ∈ V` and `V = ℂ⁷`; otherwise `p`
lies in the annihilator of `V`, which is then `ℂ⁷`, so `V = 0`.
-/

set_option autoImplicit false

open Matrix

namespace Kippenhahn7

/-- `p = e₃ + e₅`. -/
def pv : Fin 7 → ℂ := ![0, 0, 0, 1, 0, 1, 0]

/-- `wA₁` applied to a vector. -/
theorem wA₁_mulVec (x : Fin 7 → ℂ) :
    wA₁ *ᵥ x = ![0, 0, x 4, 2 * x 5, x 2 + x 6, 2 * x 3, x 4] := by
  funext i
  fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_succ, wA₁]

/-- `wA₂` applied to a vector. -/
theorem wA₂_mulVec (x : Fin 7 → ℂ) :
    wA₂ *ᵥ x = ![3 / 2 * x 4 + 1 / 2 * x 5, 1 / 2 * x 4 + 3 / 2 * x 5, 0, 0,
      3 / 2 * x 0 + 1 / 2 * x 1, 1 / 2 * x 0 + 3 / 2 * x 1, x 6] := by
  funext i
  fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_succ, wA₂]

/-- The spectral identity of `wA₁` at its simple eigenvalue `2`. -/
theorem wA₁_spectral (x : Fin 7 → ℂ) :
    wA₁ *ᵥ (wA₁ *ᵥ (wA₁ *ᵥ (wA₁ *ᵥ x))) + (2 : ℂ) • (wA₁ *ᵥ (wA₁ *ᵥ (wA₁ *ᵥ x))) -
        (2 : ℂ) • (wA₁ *ᵥ (wA₁ *ᵥ x)) - (4 : ℂ) • (wA₁ *ᵥ x) =
      (8 * (x 3 + x 5)) • pv := by
  simp only [wA₁_mulVec]
  funext i
  fin_cases i <;> simp [pv] <;> ring

/-- The seven basis vectors as literals. -/
theorem basis_literal (j : Fin 7) : (fun i => if j = i then (1 : ℂ) else 0) =
    ![![1, 0, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0, 0],
      ![0, 0, 0, 1, 0, 0, 0], ![0, 0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 0, 1, 0],
      ![0, 0, 0, 0, 0, 0, 1]] j := by
  funext i
  fin_cases j <;> fin_cases i <;> simp

/-- A subspace invariant under `wA₁, wA₂` and containing `p` is everything. -/
theorem eq_top_of_pv_mem (W : Submodule ℂ (Fin 7 → ℂ)) (h₁ : ∀ v ∈ W, wA₁ *ᵥ v ∈ W)
    (h₂ : ∀ v ∈ W, wA₂ *ᵥ v ∈ W) (hp : pv ∈ W) : W = ⊤ := by
  have mem_of_eq : ∀ {x y : Fin 7 → ℂ}, x = y → x ∈ W → y ∈ W := fun h hx => h ▸ hx
  have hg : (![1 / 2, 3 / 2, 0, 0, 0, 0, 0] : Fin 7 → ℂ) ∈ W := mem_of_eq
    (by funext i; fin_cases i <;> norm_num [mulVec, dotProduct, Fin.sum_univ_succ, wA₂, pv])
    (h₂ _ hp)
  have hh : (![0, 0, 0, 0, 3 / 2, 5 / 2, 0] : Fin 7 → ℂ) ∈ W := mem_of_eq
    (by funext i; fin_cases i <;> norm_num [mulVec, dotProduct, Fin.sum_univ_succ, wA₂])
    (h₂ _ hg)
  have hk : (![7 / 2, 9 / 2, 0, 0, 0, 0, 0] : Fin 7 → ℂ) ∈ W := mem_of_eq
    (by funext i; fin_cases i <;> norm_num [mulVec, dotProduct, Fin.sum_univ_succ, wA₂])
    (h₂ _ hh)
  have e0 : (![1, 0, 0, 0, 0, 0, 0] : Fin 7 → ℂ) ∈ W := mem_of_eq
    (by funext i; fin_cases i <;> norm_num)
    (W.add_mem (W.smul_mem (-3 / 2 : ℂ) hg) (W.smul_mem (1 / 2 : ℂ) hk))
  have e1 : (![0, 1, 0, 0, 0, 0, 0] : Fin 7 → ℂ) ∈ W := mem_of_eq
    (by funext i; fin_cases i <;> norm_num)
    (W.add_mem (W.smul_mem (7 / 6 : ℂ) hg) (W.smul_mem (-1 / 6 : ℂ) hk))
  have f0 : (![0, 0, 0, 0, 3 / 2, 1 / 2, 0] : Fin 7 → ℂ) ∈ W := mem_of_eq
    (by funext i; fin_cases i <;> norm_num [mulVec, dotProduct, Fin.sum_univ_succ, wA₂])
    (h₂ _ e0)
  have f1 : (![0, 0, 0, 0, 1 / 2, 3 / 2, 0] : Fin 7 → ℂ) ∈ W := mem_of_eq
    (by funext i; fin_cases i <;> norm_num [mulVec, dotProduct, Fin.sum_univ_succ, wA₂])
    (h₂ _ e1)
  have e4 : (![0, 0, 0, 0, 1, 0, 0] : Fin 7 → ℂ) ∈ W := mem_of_eq
    (by funext i; fin_cases i <;> norm_num)
    (W.add_mem (W.smul_mem (3 / 4 : ℂ) f0) (W.smul_mem (-1 / 4 : ℂ) f1))
  have e5 : (![0, 0, 0, 0, 0, 1, 0] : Fin 7 → ℂ) ∈ W := mem_of_eq
    (by funext i; fin_cases i <;> norm_num)
    (W.add_mem (W.smul_mem (-1 / 4 : ℂ) f0) (W.smul_mem (3 / 4 : ℂ) f1))
  have e3 : (![0, 0, 0, 1, 0, 0, 0] : Fin 7 → ℂ) ∈ W := mem_of_eq
    (by funext i; fin_cases i <;> norm_num [pv]) (W.sub_mem hp e5)
  have hq : (![0, 0, 1, 0, 0, 0, 1] : Fin 7 → ℂ) ∈ W := mem_of_eq
    (by funext i; fin_cases i <;> norm_num [mulVec, dotProduct, Fin.sum_univ_succ, wA₁])
    (h₁ _ e4)
  have e6 : (![0, 0, 0, 0, 0, 0, 1] : Fin 7 → ℂ) ∈ W := mem_of_eq
    (by funext i; fin_cases i <;> norm_num [mulVec, dotProduct, Fin.sum_univ_succ, wA₂])
    (h₂ _ hq)
  have e2 : (![0, 0, 1, 0, 0, 0, 0] : Fin 7 → ℂ) ∈ W := mem_of_eq
    (by funext i; fin_cases i <;> norm_num) (W.sub_mem hq e6)
  have he : ∀ j : Fin 7, (fun i => if j = i then (1 : ℂ) else 0) ∈ W := by
    intro j
    rw [basis_literal]
    fin_cases j
    exacts [e0, e1, e2, e3, e4, e5, e6]
  rw [eq_top_iff]
  intro v _
  rw [pi_eq_sum_univ v]
  exact W.sum_mem fun i _ => W.smul_mem _ (he i)

/-- The annihilator of `V` for the bilinear dot product `w ⬝ᵥ x`. -/
def dotAnn (V : Submodule ℂ (Fin 7 → ℂ)) : Submodule ℂ (Fin 7 → ℂ) where
  carrier := {w | ∀ x ∈ V, w ⬝ᵥ x = 0}
  add_mem' := by
    intro a b ha hb x hx
    rw [add_dotProduct, ha x hx, hb x hx, add_zero]
  zero_mem' := by
    intro x _
    exact zero_dotProduct x
  smul_mem' := by
    intro c a ha x hx
    rw [smul_dotProduct, ha x hx, smul_zero]

/-- For a symmetric `A`, the annihilator of an `A`-invariant subspace is `A`-invariant. -/
theorem mulVec_mem_dotAnn {A : Matrix (Fin 7) (Fin 7) ℂ} (hA : Aᵀ = A)
    {V : Submodule ℂ (Fin 7 → ℂ)} (hV : ∀ v ∈ V, A *ᵥ v ∈ V) {w : Fin 7 → ℂ}
    (hw : w ∈ dotAnn V) : A *ᵥ w ∈ dotAnn V := by
  intro x hx
  rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, hA, dotProduct_comm]
  exact hw _ (hV x hx)

/-- `wA₁, wA₂` have no common invariant subspace other than `0` and `ℂ⁷`. -/
theorem not_isReducible_W7 : ¬ IsReducible wA₁ wA₂ := by
  rintro ⟨V, hbot, htop, h₁, h₂⟩
  by_cases hx : ∃ x ∈ V, x 3 + x 5 ≠ 0
  · obtain ⟨x, hxV, hx0⟩ := hx
    apply htop
    apply eq_top_of_pv_mem V h₁ h₂
    have a1 := h₁ _ hxV
    have a2 := h₁ _ a1
    have a3 := h₁ _ a2
    have a4 := h₁ _ a3
    have hmem : (8 * (x 3 + x 5)) • pv ∈ V := by
      rw [← wA₁_spectral x]
      exact V.sub_mem (V.sub_mem (V.add_mem a4 (V.smul_mem _ a3)) (V.smul_mem _ a2))
        (V.smul_mem _ a1)
    have h8 : (8 * (x 3 + x 5)) ≠ 0 := mul_ne_zero (by norm_num) hx0
    have := V.smul_mem (8 * (x 3 + x 5))⁻¹ hmem
    rwa [smul_smul, inv_mul_cancel₀ h8, one_smul] at this
  · simp only [not_exists, not_and, not_not] at hx
    apply hbot
    have hp : pv ∈ dotAnn V := by
      intro x hxV
      have := hx x hxV
      simpa [pv, dotProduct, Fin.sum_univ_succ] using this
    have hT := eq_top_of_pv_mem (dotAnn V)
      (fun w hw => mulVec_mem_dotAnn wA₁_transpose h₁ hw)
      (fun w hw => mulVec_mem_dotAnn wA₂_transpose h₂ hw) hp
    rw [eq_bot_iff]
    intro x hxV
    rw [Submodule.mem_bot]
    funext j
    have hj : (Pi.single j 1 : Fin 7 → ℂ) ∈ dotAnn V := hT ▸ Submodule.mem_top
    have := hj x hxV
    rwa [single_dotProduct, one_mul] at this

end Kippenhahn7
