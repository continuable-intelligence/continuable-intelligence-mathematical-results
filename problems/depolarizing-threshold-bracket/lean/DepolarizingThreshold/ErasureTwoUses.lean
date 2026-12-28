import DepolarizingThreshold.ErasureTwoUsesGram

/-! Two uses of the depolarizing channel beside the half-erasure channel pass the Schwarz test from
the threshold of one use.

The kernel checks the split `2916 c = 2916 p + Γ n` of the coefficient table row by row
(`czTwo_split`) and the weights of the certificate on the bracket `[etaLo, etaHi]` of `η_E`
(`weights_two_pos`); with the Gram tables (`pzTwo_gram`, `nzTwo_gram`) the law
`schwarz_identity_two_of` writes `23328 F` as a sum of weighted squares with positive weights at
`η_E`. Consumers: `schwarzTest_two_uses_root` (the test of `D_p^{⊗2} ⊗ E` at
`p_E = 3(1 - η_E)/4`) and `schwarzTest_two_uses_of_cubic` (every `p ≤ 3/4` with `y³ - 4y + 2 ≤ 0`,
`y = 2 - 4p/3`, by monotonicity in `p`): the threshold of two uses with the half-erasure channel
is at most the threshold `p_E` of one use.

Tactic marks: `decide +kernel` 6 uses, each on one row of a fixed table of the certificate
(`czTwo_split_zero` ... `czTwo_split_four`) or on its weights (`weights_two_pos`); `fin_cases`:
none; `omega`: none.
-/

set_option autoImplicit false

open Matrix
open scoped Kronecker ComplexOrder

namespace DepolarizingThreshold

namespace HalfErasure

/-- The split of the coefficient table on the row `g₁ = 0` (fixed certificate, `decide +kernel`). -/
theorem czTwo_split_zero : ∀ g₂ h, cscale 2916 (czTwo (0, g₂) h) =
    cscale 2916 (pzTwo (0, g₂) h) + ∑ e₁, csparse (gammaD e₁ 0) (∑ e₂, csparse (gammaD e₂ g₂)
      (∑ f, csparse (gammaE f h) (nzTwo (e₁, e₂) f))) := by
  decide +kernel

/-- The split of the coefficient table on the row `g₁ = 1` (fixed certificate, `decide +kernel`). -/
theorem czTwo_split_one : ∀ g₂ h, cscale 2916 (czTwo (1, g₂) h) =
    cscale 2916 (pzTwo (1, g₂) h) + ∑ e₁, csparse (gammaD e₁ 1) (∑ e₂, csparse (gammaD e₂ g₂)
      (∑ f, csparse (gammaE f h) (nzTwo (e₁, e₂) f))) := by
  decide +kernel

/-- The split of the coefficient table on the row `g₁ = 2` (fixed certificate, `decide +kernel`). -/
theorem czTwo_split_two : ∀ g₂ h, cscale 2916 (czTwo (2, g₂) h) =
    cscale 2916 (pzTwo (2, g₂) h) + ∑ e₁, csparse (gammaD e₁ 2) (∑ e₂, csparse (gammaD e₂ g₂)
      (∑ f, csparse (gammaE f h) (nzTwo (e₁, e₂) f))) := by
  decide +kernel

/-- The split of the coefficient table on the row `g₁ = 3` (fixed certificate, `decide +kernel`). -/
theorem czTwo_split_three : ∀ g₂ h, cscale 2916 (czTwo (3, g₂) h) =
    cscale 2916 (pzTwo (3, g₂) h) + ∑ e₁, csparse (gammaD e₁ 3) (∑ e₂, csparse (gammaD e₂ g₂)
      (∑ f, csparse (gammaE f h) (nzTwo (e₁, e₂) f))) := by
  decide +kernel

/-- The split of the coefficient table on the row `g₁ = 4` (fixed certificate, `decide +kernel`). -/
theorem czTwo_split_four : ∀ g₂ h, cscale 2916 (czTwo (4, g₂) h) =
    cscale 2916 (pzTwo (4, g₂) h) + ∑ e₁, csparse (gammaD e₁ 4) (∑ e₂, csparse (gammaD e₂ g₂)
      (∑ f, csparse (gammaE f h) (nzTwo (e₁, e₂) f))) := by
  decide +kernel

/-- The split `2916 c = 2916 p + Γ n` of the coefficient table. -/
theorem czTwo_split : ∀ g h, cscale 2916 (czTwo g h) = cscale 2916 (pzTwo g h) +
    ∑ e₁, csparse (gammaD e₁ g.1) (∑ e₂, csparse (gammaD e₂ g.2)
      (∑ f, csparse (gammaE f h) (nzTwo (e₁, e₂) f))) := fun g h =>
  forall_fin_five (P := fun g₁ => ∀ g₂ h, cscale 2916 (czTwo (g₁, g₂) h) =
    cscale 2916 (pzTwo (g₁, g₂) h) + ∑ e₁, csparse (gammaD e₁ g₁) (∑ e₂, csparse (gammaD e₂ g₂)
      (∑ f, csparse (gammaE f h) (nzTwo (e₁, e₂) f))))
    czTwo_split_zero czTwo_split_one czTwo_split_two czTwo_split_three czTwo_split_four g.1 g.2 h

/-- The weights are positive on the bracket (fixed certificate, `decide +kernel`). -/
theorem weights_two_pos : (∀ q ∈ certP, 0 < lowerBound etaLo etaHi q.w) ∧
    ∀ q ∈ certN, 0 < lowerBound etaLo etaHi q.w := by
  decide +kernel

theorem nonneg_of_nonneg_mul_23328 {F : ℂ} (h : 0 ≤ (23328 : ℂ) * F) : 0 ≤ F := by
  have e : F = ((1 / 23328 : ℝ) : ℂ) * ((23328 : ℂ) * F) := by
    push_cast
    ring
  rw [e]
  exact mul_nonneg (Complex.zero_le_real.mpr (by norm_num)) h

/-- `D_p^{⊗2} ⊗ E` passes the Schwarz test at `p_E = 3(1 - η_E)/4`, `η_E` the root in the
bracket. -/
theorem schwarzTest_two_uses_root {η : ℝ} (hη : η ^ 3 + 3 * η ^ 2 - η - 1 = 0)
    (hlo : (etaLo : ℝ) ≤ η) (hhi : η ≤ etaHi) :
    SchwarzTest (tensor (krausPow (depolarizing (3 * (1 - η) / 4)) 2) halfErasure) := by
  have hlo' : (0 : ℝ) ≤ η := le_trans (by norm_num [etaLo]) hlo
  have hhi' : η ≤ 1 := le_trans hhi (by norm_num [etaHi])
  have h0 : (0 : ℚ) ≤ etaLo := by norm_num [etaLo]
  intro L
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
  · simp only [IsHermitian, conjTranspose_sub, conjTranspose_smul, ← adjointMap_conjTranspose,
      conjTranspose_add, conjTranspose_mul, conjTranspose_conjTranspose, star_ofNat]
  · refine nonneg_of_nonneg_mul_23328 ?_
    rw [schwarz_identity_two_of hη _ (heisKernel_two_uses hlo' hhi') certP certN certP_supported
      certN_supported pzTwo nzTwo pzTwo_gram nzTwo_gram czTwo_split x L]
    refine add_nonneg (List.sum_nonneg fun a ha => ?_) (List.sum_nonneg fun a ha => ?_)
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp ha
      exact mul_nonneg (Complex.zero_le_real.mpr
        (ceval_pos_of_lowerBound h0 hlo hhi (weights_two_pos.1 q hq)).le)
        (dotProduct_star_self_nonneg _)
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp ha
      exact mul_nonneg (Complex.zero_le_real.mpr
        (ceval_pos_of_lowerBound h0 hlo hhi (weights_two_pos.2 q hq)).le)
        (dotProduct_star_self_nonneg _)

/-- The satisfaction side of the threshold of two uses with the half-erasure channel:
`D_p^{⊗2} ⊗ E` passes the Schwarz test whenever `y³ - 4y + 2 ≤ 0`, `y = 2 - 4p/3`, and
`p ≤ 3/4`. -/
theorem schwarzTest_two_uses_of_cubic {p : ℝ} (h0 : 0 ≤ p) (hp : p ≤ 3 / 4)
    (hc : (2 - 4 * p / 3) ^ 3 - 4 * (2 - 4 * p / 3) + 2 ≤ 0) :
    SchwarzTest (tensor (krausPow (depolarizing p) 2) halfErasure) := by
  obtain ⟨η, hη, hlo, hhi⟩ := exists_root
  have hlo' : (67 / 100 : ℝ) ≤ η := le_trans (by norm_num [etaLo]) hlo
  have hhi' : η ≤ 1 := le_trans hhi (by norm_num [etaHi])
  have hpE : 3 * (1 - η) / 4 ≤ p := by
    by_contra hlt
    have hlt' : p < 3 * (1 - η) / 4 := not_le.mp hlt
    have hu : η < 1 - 4 * p / 3 := by linarith
    have e : (2 - 4 * p / 3) ^ 3 - 4 * (2 - 4 * p / 3) + 2 =
        (1 - 4 * p / 3) ^ 3 + 3 * (1 - 4 * p / 3) ^ 2 - (1 - 4 * p / 3) - 1 := by ring
    have hfac : ((1 - 4 * p / 3) ^ 3 + 3 * (1 - 4 * p / 3) ^ 2 - (1 - 4 * p / 3) - 1) -
        (η ^ 3 + 3 * η ^ 2 - η - 1) = ((1 - 4 * p / 3) - η) * ((1 - 4 * p / 3) ^ 2 +
          (1 - 4 * p / 3) * η + η ^ 2 + 3 * (1 - 4 * p / 3) + 3 * η - 1) := by ring
    have hu0 : (0 : ℝ) < 1 - 4 * p / 3 := by linarith
    have hη0 : (0 : ℝ) < η := by linarith
    have hm : 0 < (1 - 4 * p / 3) * η := mul_pos hu0 hη0
    have hs1 := sq_nonneg (1 - 4 * p / 3)
    have hs2 := sq_nonneg η
    have hpos : 0 < ((1 - 4 * p / 3) - η) * ((1 - 4 * p / 3) ^ 2 + (1 - 4 * p / 3) * η + η ^ 2 +
        3 * (1 - 4 * p / 3) + 3 * η - 1) :=
      mul_pos (by linarith) (by linarith)
    linarith
  exact schwarzTest_tensor_krausPow_mono (by linarith) hpE hp
    (schwarzTest_two_uses_root hη hlo hhi)

end HalfErasure

end DepolarizingThreshold
