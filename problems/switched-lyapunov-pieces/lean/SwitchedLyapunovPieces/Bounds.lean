import SwitchedLyapunovPieces.Upper

set_option autoImplicit false

/-!
# A certificate with `m` pieces bounds the solutions
-/

namespace SwitchedLyapunovPieces

open Matrix

variable {n N : ℕ}

/-- A positive definite form dominates a multiple of the squared norm. -/
theorem exists_mul_norm_sq_le_quad {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosDef) :
    ∃ c > 0, ∀ x, ‖x‖ ^ 2 ≤ c * quad P x := by
  obtain ⟨B, rfl⟩ := exists_gram hP.posSemidef
  have hinj : LinearMap.ker B.mulVecLin = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro x hx
    by_contra hx0
    have h1 := quad_pos hP hx0
    have h2 : B *ᵥ x = 0 := hx
    rw [quad_gram, h2] at h1
    simp at h1
  obtain ⟨K, hK0, hK⟩ := B.mulVecLin.exists_antilipschitzWith hinj
  have hKpos : (0 : ℝ) < K := hK0
  refine ⟨K ^ 2, by positivity, fun x => ?_⟩
  have h1 : ‖x‖ ≤ K * ‖B *ᵥ x‖ := by
    have := hK.le_mul_dist x 0
    simpa using this
  have h2 : ‖B *ᵥ x‖ ^ 2 ≤ quad (Bᵀ * B) x := by
    rw [quad_gram]
    have hnn : 0 ≤ ∑ r, (B *ᵥ x) r ^ 2 := Finset.sum_nonneg fun r _ => sq_nonneg _
    refine (Real.le_sqrt (norm_nonneg _) hnn).1 ?_
    rw [pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
    intro r
    refine Real.abs_le_sqrt ?_
    exact Finset.single_le_sum (f := fun r => (B *ᵥ x) r ^ 2) (fun i _ => sq_nonneg _)
      (Finset.mem_univ r)
  calc ‖x‖ ^ 2 ≤ (K * ‖B *ᵥ x‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg x) h1 2
    _ = K ^ 2 * ‖B *ᵥ x‖ ^ 2 := mul_pow _ _ _
    _ ≤ K ^ 2 * quad (Bᵀ * B) x := mul_le_mul_of_nonneg_left h2 (by positivity)

/-- A form is dominated by a multiple of the squared norm. -/
theorem exists_quad_le_mul_norm_sq {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosSemidef) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ x, quad P x ≤ c * ‖x‖ ^ 2 := by
  obtain ⟨B, rfl⟩ := exists_gram hP
  let L := LinearMap.toContinuousLinearMap B.mulVecLin
  refine ⟨n * ‖L‖ ^ 2, by positivity, fun x => ?_⟩
  rw [quad_gram]
  have hx : ∀ r ∈ Finset.univ, (B *ᵥ x) r ^ 2 ≤ (‖L‖ * ‖x‖) ^ 2 := fun r _ => by
    have h1 : |(B *ᵥ x) r| ≤ ‖L x‖ := norm_le_pi_norm (B *ᵥ x) r
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (h1.trans (L.le_opNorm x)) 2
  refine (Finset.sum_le_card_nsmul _ _ _ hx).trans (le_of_eq ?_)
  rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- A certificate with `m` pieces bounds the solutions at the same rate. -/
theorem HasMaxQuad.expBounded {A : Fin N → Matrix (Fin n) (Fin n) ℝ} {m : ℕ} {a : ℝ} (hm : 1 ≤ m)
    (h : HasMaxQuad A m a) : ExpBounded A a := by
  obtain ⟨P, hP, hdecay⟩ := h.hasQuad hm
  obtain ⟨c, hc, hlow⟩ := exists_mul_norm_sq_le_quad hP
  obtain ⟨d, hd, hupp⟩ := exists_quad_le_mul_norm_sq hP.posSemidef
  refine ⟨Real.sqrt (c * (m * d)), fun t Φ hΦ x => ?_⟩
  have hE : Real.exp (-2 * a * t) = Real.exp (-a * t) ^ 2 := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
  calc ‖Φ *ᵥ x‖ ^ 2 ≤ c * quad P (Φ *ᵥ x) := hlow _
    _ ≤ c * (m * (Real.exp (-2 * a * t) * (d * ‖x‖ ^ 2))) := by
        refine mul_le_mul_of_nonneg_left ((hdecay t Φ hΦ x).trans ?_) hc.le
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (hupp x) (Real.exp_pos _).le) (Nat.cast_nonneg m)
    _ = c * (m * d) * Real.exp (-a * t) ^ 2 * ‖x‖ ^ 2 := by
        rw [hE]
        ring
    _ = (Real.sqrt (c * (m * d)) * Real.exp (-a * t) * ‖x‖) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]

end SwitchedLyapunovPieces
